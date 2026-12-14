#ifndef BLAME_H
#define BLAME_H

#include "types.h"

// Run-time errors other than blame
void runtime_error(const char *fmt, ...) __attribute__((noreturn, format(printf, 1, 2)));

#ifndef STATIC

// Blame
void blame(uint32_t, uint8_t) __attribute__((noreturn));

#endif //STATIC

#endif
