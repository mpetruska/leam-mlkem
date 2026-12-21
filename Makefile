.PHONY: usage

usage:
	@echo "usage: make <command>"
	@echo "Available commands:"
# ML-KEM
	@echo " - ML-KEM"
	@echo "   - build_mlkem: Build the MLKEM library and the mlkem executable."
	@echo "   - clean_mlkem: Clean compiled lean files for the MLKEM library."
	@echo "   - check_mlkem: Same as build_mlkem but also checks that each lean file"
	@echo "                  in the MLKEM library is considered during compilation."
	@echo "   - run_demo: Run key generation, encapsulation and decapsulation"
	@echo "               with every scheme (ML-KEM, Kyber, the TLS hybrid"
	@echo "               groups and X-Wing)."
# Test vectors
	@echo " - Test vectors"
	@echo "   - gen_acvp_vectors: (Re)generate test/vectors/acvp-*.txt from the NIST"
	@echo "                       ACVP-Server ML-KEM vectors (needs network access"
	@echo "                       and curl)."
	@echo "                       PER_GROUP=N keeps at most N test cases of each ACVP"
	@echo "                       test group (default 10)."
# Test suite
	@echo " - Tests"
	@echo "   - build_tests: Build and run the test suite (lake test)."
	@echo "   - clean_tests: Clean compiled lean files for the Test suite."
	@echo "   - check_tests: Build the test suite (without running it) and check that"
	@echo "                  each lean file in the Test suite is considered during"
	@echo "                  compilation."
# Interoperability
	@echo " - Interoperability"
	@echo "   - interop_openssl: Cross-check ML-KEM, X25519/P-256/P-384 ECDH and the"
	@echo "                      RFC 10024 hybrid groups against OpenSSL (version 3.5+)."
	@echo "                      ROUNDS=N runs N rounds per scheme (default 3)."

.PHONY: build_mlkem
build_mlkem:
	lake build MLKEM mlkem

.PHONY: clean_mlkem
clean_mlkem:
	lake clean

.PHONY: check_mlkem
check_mlkem: clean_mlkem
	./scripts/check_lean_project_compilation.sh MLKEM

.PHONY: run_demo
run_demo:
	lake exe mlkem demo

# Maximum number of test cases kept from each ACVP test group.
PER_GROUP ?= 10

.PHONY: gen_acvp_vectors
gen_acvp_vectors:
	lake exe fetch_acvp --per-group $(PER_GROUP)

.PHONY: build_tests
build_tests:
	lake test

.PHONY: clean_tests
clean_tests:
	lake clean

.PHONY: check_tests
check_tests: clean_tests
	./scripts/check_lean_project_compilation.sh Tests

# Number of interoperability rounds per scheme.
ROUNDS ?= 3

.PHONY: interop_openssl
interop_openssl:
	./scripts/openssl_interop.sh $(ROUNDS)

# Aggregate commands
# To maintain when you add new components
.PHONY: build_all
build_all: build_mlkem build_tests

.PHONY: clean_all
clean_all: clean_mlkem clean_tests

.PHONY: check_all
check_all: check_mlkem check_tests
