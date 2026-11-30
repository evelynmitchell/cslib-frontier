# One-job GitHub Actions runner for Fly Machines (see README.md in this directory).
# Debian stable. The runner's own dependency script is not used: it looks for version-numbered
# library packages, which change between Debian releases, so its .NET runtime dependencies are
# installed below by names that do not (`libicu-dev` and `libssl-dev` pull the current libraries).
FROM debian:trixie-slim

SHELL ["/bin/bash", "-o", "pipefail", "-c"]
ARG DEBIAN_FRONTEND=noninteractive
RUN apt-get update \
 && apt-get install -y --no-install-recommends \
      ca-certificates curl git jq python3 sudo zstd xz-utils unzip tar gzip coreutils procps \
      libicu-dev libssl-dev libkrb5-3 zlib1g \
 && rm -rf /var/lib/apt/lists/*

# The latest Actions runner, checked against the SHA-256 published in its release notes. Rebuild
# the image at least monthly: an outdated runner updates itself at every start.
RUN set -eux; \
    release="$(curl -fsSL https://api.github.com/repos/actions/runner/releases/latest)"; \
    version="$(jq -r .tag_name <<<"$release" | sed 's/^v//')"; \
    sum="$(jq -r .body <<<"$release" | sed -n 's/.*<!-- BEGIN SHA linux-x64 -->\([0-9a-f]\{64\}\)<!-- END SHA linux-x64 -->.*/\1/p')"; \
    test -n "$sum"; \
    curl -fsSL -o /tmp/runner.tgz \
      "https://github.com/actions/runner/releases/download/v${version}/actions-runner-linux-x64-${version}.tar.gz"; \
    echo "${sum}  /tmp/runner.tgz" | sha256sum -c -; \
    mkdir -p /opt/actions-runner; \
    tar -xzf /tmp/runner.tgz -C /opt/actions-runner; \
    rm /tmp/runner.tgz
RUN useradd --create-home --shell /bin/bash runner \
 && echo 'runner ALL=(ALL) NOPASSWD:ALL' > /etc/sudoers.d/runner \
 && chmod 0440 /etc/sudoers.d/runner

COPY entrypoint.sh /usr/local/bin/entrypoint.sh
ENTRYPOINT ["/usr/local/bin/entrypoint.sh"]
