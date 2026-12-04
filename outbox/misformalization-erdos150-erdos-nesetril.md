# Possible scope mismatch: Erdos150 erdos_nesetril

Status: draft only; not sent. The intended scope remains uncertain (see also upstream issue [`google-deepmind/formal-conjectures#8272`](https://github.com/google-deepmind/formal-conjectures/issues/8272)).

The current target negates an equality for every natural m. The five-cycle
already has five distinct inclusion-minimal vertex cuts:
{0,2}, {0,3}, {1,3}, {1,4}, {2,4}. Therefore c(5) >= 5 > 3 and m=1
refutes the literal universal equality. This does not depend on an empty or
unbounded supremum: the proof bounds all cut counts by 2^n before using sSup.

The exact candidate checks locally with zero errors and no proof gaps
(work/goal-150-exact-try1-20261115.log). The only warning is documentation
placement. It has not been submitted to the full acceptance checker and is
not counted as an accepted claim.

The original 1988 paper, page1 question2, appears to propose the same equality:
https://users.renyi.hu/~p_erdos/1988-27.pdf
The extracted formula has imperfect OCR. No inspectable page image was
returned by the screenshot tool. The 2024 paper explicitly distinguishes the
global count c(n) from a fixed-terminal count g(n-2), and studies their common
exponential growth rate:
https://arxiv.org/html/2409.02974v1

The upstream docstring cites a growth-rate lower bound as the negative answer.
The five-cycle argument establishes neither failure for all sufficiently large
m nor a growth-rate improvement. It may be an intentional weak literal variant,
an omitted eventual/asymptotic qualifier, or an ambiguity inherited from the
informal source. Please clarify the intended scope before promoting this
small finite counterexample as the cited result. No upstream edit is proposed
without resolving that distinction.
