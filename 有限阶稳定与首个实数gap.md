# 从有限阶稳定到首个实数 gap

把各阶的稳定见证分开寻找，得到下界 $D$。把它们接成一条逐步提高初等性的链，恰好到达首个实数 gap $g$。两者之间有一列严格递增的高度，可以用新实数的定义复杂度来区分。

## 1　两个端点

写 $a\prec_n b$ 表示 $a<b$ 且 $L_a\prec_{\Sigma_n}L_b$，允许来自小结构的任意有限元组作参数。取 $n\ge1$，使用集合论的 Lévy 层级。初等性可以按无界量词前束、内核为有界公式的惯例理解。本文的 $\Delta_n$ 指同一集合及其补集都有 $\Sigma_n$ 定义，等价性在指定的结构里判断。

令 $R_\theta=L_\theta\cap\mathcal P(\omega)$，并置

$$
s_n=\min\{a:\exists b\ (a\prec_n b)\},\qquad
D=\sup_{n\ge1}s_n,\qquad
g=\min\{\theta:R_{\theta+1}=R_\theta\}.
$$

$g$ 也就是通常记为 $\beta_0$ 的首个实数 gap 起点。由 Marek–Srebrny 的刻画，$L_g$ 满足去幂集的 ZFC 和 $V=\mathrm{HC}$。这里用到全分离、替代及可定义良序。在 $L_g$ 内，对每个固定的 $n$ 都可作反射，取得任意高的 $a\prec_n g$。具体地，从任意高度开始，每步用部分真谓词和收集，给当前层中所有参数所需的有限阶存在见证找一个共同的层界。迭代 $\omega$ 步的并满足相应的 Tarski–Vaught 条件。可定义的 $L$ 良序在这里也可用来从替代得到收集。

**先看链如何接起来。** 下式的左边对每个 $n$ 单独选链，右边用同一条链。

$$
\begin{aligned}
D&=\sup_{n\ge1}\min\{\sup_i a_i:
             \forall i<\omega\ (a_i\prec_n a_{i+1})\},\\
g&=\min\{\sup_i a_i:
             \forall i<\omega\ (a_i\prec_{i+1}a_{i+1})\}.
\end{aligned}
$$

两处的链都从外部取。第一式将在第 3 节证明。第二式中，设 $\theta=\sup_i a_i$。固定 $k$ 后，尾链保持 $\Sigma_k$ 初等性，取并得到充分靠后的 $a_i\prec_k\theta$。若一个实数在 $L_\theta$ 上由 $\Sigma_k$ 公式和参数 $p$ 定义，就选这样的 $a_i$ 包含 $p$ 和 $\omega$。同一公式在 $L_{a_i}$ 上给出同一实数，它属于 $L_{a_i+1}\subset L_\theta$。每个公式都有有限复杂度，故 $\theta$ 是 gap。反过来，依次取严格递增的 $a_i\prec_{i+1}g$，相邻两层都对 $L_g$ 保持所需的初等性，故链成立，其上确界必为 $g$。

## 2　第一轮的四个刻度

先用一个局部条件来保留原问题中的全部有限阶稳定性。

$$
P_1(\theta)\ \Longleftrightarrow\
\theta>\omega\ \land\
\forall t<\theta\ \forall n\ge1\
\exists a,b\ (t<a\prec_n b<\theta).
$$

下面会证明 $\min P_1=D$。在满足 $P_1$ 的高度中，依次考察以下四个最小值。

| 记号 | 最小值的取法 |
| --- | --- |
| $d_{1,n}$ | 首个在 $L_\theta$ 上没有新 $\Delta_n$ 实数的高度 |
| $s_{1,n}$ | 首个可作稳定对下端的 $a$，即有 $a\prec_n b$，且 $a,b$ 均满足 $P_1$ |
| $t_{1,n}$ | 上一行所有合格稳定对中，上端 $b$ 的最小值 |
| $c_{1,n}$ | 首个有无界多个 $a\prec_n\theta$ 的高度，也恰是首个没有新 $\Sigma_n$ 实数的高度 |

“没有新 $\Gamma$ 实数”指在 $L_\theta$ 上用 $\Gamma$ 公式和参数定义出的每个 $\omega$ 的子集都已经属于 $L_\theta$。$s_{1,n},t_{1,n}$ 分别最小化两个坐标，定义不要求它们来自同一对。

**结论**　令 $c_{1,0}=D$，则对每个 $n\ge1$ 都有

$$
\boxed{c_{1,n-1}<d_{1,n}<s_{1,n}<t_{1,n}<c_{1,n}}
$$

特别地，$L_D$ 上已经有新的 $\Delta_1$ 实数，$D$ 不容许。$d_{1,1}$ 是满足 $P_1$ 的首个容许序数。$c_{1,1}$ 是满足 $P_1$ 的首个非投射序数。在每个 $c_{1,n}$ 上，所有 $\Sigma_n$ 定义都只能给出旧实数，却有一个新的 $\Delta_{n+1}$ 实数。

**如何再做一轮**　把 $P_1$ 定义里的稳定对加上一条要求，即两个端点都要满足 $P_1$，得到 $P_2$。则

$$
D< c_{1,1}<c_{1,2}<\cdots
\quad\text{且}\quad
\sup_{n\ge1}c_{1,n}=\min P_2<g .
$$

同一过程可以反复进行。最早的几轮都是从下面定义的，定义里不需要引用 $g$。

## 3　两个稳定性引理与下界

记

$$
C_n(\theta)\ \Longleftrightarrow\
\theta>\omega\ \land\ \forall t<\theta\ \exists a\ (t<a\prec_n\theta).
$$

**引理 A**　若 $a\prec_{n+1}b$，则 $C_n(a)$。

首先，$a\prec_1 b$ 迫使 $a>\omega$ 且 $a$ 是极限。否则大的结构会看到非零极限序数或比给定最大序数更大的序数，小的结构却看不到。$L_a$ 还满足 KP。特别地，对有界公式的收集实例，如果小结构中每个输入都有见证，大结构可以用集合 $L_a$ 收集它们，再由 $\Sigma_1$ 初等性反射回去。若 $a\prec_2 b$，则 $b$ 也是极限，因为“存在最大序数”是 $\Sigma_2$ 断言。

对固定 $n\ge1$，在极限层 $L_b$ 中，“$L_u\prec_{\Sigma_n} V$”可以用 $\Pi_n$ 公式表达。只需检查从大结构向小结构的真值传递，反向由低一阶的初等性归纳得到。对每个 $t<a$，在 $L_b$ 中

$$
\exists u>t\ (L_u\prec_{\Sigma_n} V)
$$

由 $u=a$ 见证。这是 $\Sigma_{n+1}$ 断言，故在 $L_a$ 中也成立。这证明了引理。关于部分真谓词的复杂度，见文末 Anglès d’Auriac 的命题 II.35。

**引理 B**　若 $C_n(\theta)$，则对任何 $t<\theta$，都能选到 $t<a<b<\theta$，使得 $a,b\prec_n\theta$，因而 $a\prec_n b$。反过来，递增的 $\Sigma_n$ 初等链对它的并仍保持 $\Sigma_n$ 初等性。这是把每一阶存在量词的见证放进足够靠后的链成员，再对公式归纳的直接结果。

令 $c_{0,n}=\min\{\theta:C_n(\theta)\}$。这些最小值存在，因为 $C_n(g)$。由两条引理，

$$
s_n<c_{0,n}\le s_{n+1}.
$$

因此 $\sup_n c_{0,n}=D$。给定 $t<D$ 和 $n$，取 $m\ge n$ 使 $t<c_{0,m}<D$，用引理 B 可在 $D$ 内找到高于 $t$ 的所需稳定对。反过来，若 $P_1(\theta)$，则每个 $s_n<\theta$，所以 $D\le\theta$。这就证明了 $\min P_1=D$。引理 B 还允许在 $c_{0,n}$ 下选一条无限的 $\Sigma_n$ 初等链，链的极限介于 $s_n$ 和 $c_{0,n}$ 之间，得到第 1 节第一式。

### 在 $D$ 之后重新寻找首个稳定下端

给定 $\rho<g$，定义

$$
F(\rho)=\sup_{n\ge1}\min\{a>\rho:\exists b\ (a\prec_n b)\}.
$$

在上面的夹逼证明里，同时要求 $s_n$ 的下端和 $c_{0,n}$ 的高度大于 $\rho$。引理 B 可以选取高于 $\rho$ 的两个点，所以证明逐字适用，给出

$$
\boxed{F(\rho)=\min\{\theta>\rho:P_1(\theta)\}.}
$$

因此 $F(0)=D$，$F(D)$ 正好是第二个 $P_1$ 点。记 $D^+$ 为严格大于 $D$ 的首个容许序数。则

$$
D<D^+<F(D)<F^2(D)<\cdots
<\sup_{m<\omega}F^m(D)<d_{1,1}.
$$

前两步用到 $F(D)$ 是容许序数的极限。最后一步可在任意满足 $P_1$ 的容许层 $L_\theta$ 中证明。给定 $\rho<\theta$，对每个 $n$ 选取 $\rho<a\prec_n b<\theta$。由 $\Sigma_1$ 收集，所有这些见证都有共同的高度界，故 $F(\rho)<\theta$。又因“$u$ 是大于 $\rho$ 的首个 $P_1$ 点”可用一张截至 $u$ 的计算表验证，有限次迭代的图也是 $\Sigma_1$ 的。再次对 $m\in\omega$ 使用收集，就把整列限制在 $\theta$ 以下。计算表的细节见下一节，$d_{1,1}$ 的容许性见第 6 节。

## 4　把条件迭代到超限

定义 $P_0(\theta)$ 为 $\theta>\omega$。用下面的统一递归处理后继和极限两种情形。

$$
\begin{aligned}
P_\xi(\theta)\ \Longleftrightarrow\ 
 &\theta>\omega\ \land\
 \forall \nu<\xi\ \forall t<\theta\ \forall n\ge1\\
 &\exists a,b\,\big(t<a\prec_n b<\theta
       \land P_\nu(a)\land P_\nu(b)\big).
\end{aligned}
$$

这些条件随 $\xi$ 增强。后继步只要检查最后一个 $\nu$，极限步就是取交。每个 $P_\xi$ 对严格递增序列的非平凡上确界封闭。$\xi>0$ 时，$P_\xi(\theta)$ 保证 $\theta$ 是容许序数的极限，因为 $a\prec_1 b$ 的下端容许。

### 为什么可以把条件向下传

**集合层的统一检查。** 在容许集里，给定序数 $\nu,u,v$ 和自然数 $n$，检查 $P_\nu(u)$、$u\prec_n v$、$C_n(u)$ 是 $\Delta_1$ 的。构造到所需高度为止的 $L$ 层及其集合结构的满足关系，再递归填写所有 $\eta\le\nu$、$w\le u$ 的 $P_\eta(w)$ 真值即可。每一步只用已经给定的集合做有界检查，用 KP 的递归定理和收集可得到这张表。也可以把这些计算表作为存在见证，肯定和否定答案都由唯一正确的表认证。容许层的极限同样能对每组给定参数完成检查，因为它们一起落在某个较低的容许层中。

这只涉及作为集合出现的 $L_u$ 的满足关系。对当前整个宇宙 $V$ 的初等性，仍须像引理 A 那样先固定 $n$。

**向下传递。** 若 $P_\xi(\theta)$、$\xi<a\prec_1\theta$，则 $P_\xi(a)$。对每个 $\nu<\xi,t<a,n\ge1$，所需的一对端点以及它们的计算表存在，是 $\Sigma_1$ 断言。它在 $L_\theta$ 里有见证，所以在 $L_a$ 里也有见证。$\xi=0$ 时结论直接成立。

**上界。** 对每个 $\xi<g$ 都有 $P_\xi(g)$。归纳时，给定 $\nu<\xi$，选两个高于 $\nu,t$ 的 $a,b\prec_n g$，由向下传递得到 $P_\nu(a),P_\nu(b)$。再取任意 $\xi<a\prec_1 g$ 就得到低于 $g$ 的 $P_\xi$ 点。若还需要 $C_n(a)$，取 $a\prec_{n+1}g$ 即可。

### 一轮的定义与极限

以后令 $0<\xi<g$，记

$$
\begin{aligned}
c_{\xi,0}&=\min\{\theta>\xi:P_\xi(\theta)\},\\
c_{\xi,n}&=\min\{\theta>\xi:P_\xi(\theta)\land C_n(\theta)\}
\quad(n\ge1),\\
Q_{\xi,n}&=\{(a,b):\xi<a\prec_n b,\ P_\xi(a),\ P_\xi(b)\}.
\end{aligned}
$$

令 $s_{\xi,n},t_{\xi,n}$ 分别为 $Q_{\xi,n}$ 的最小第一、第二坐标。最小化时加上 $\theta>\xi$ 是为处理超限迭代的固定点。对于 $\xi<D$ 的所有正轮次，此限制自动成立。

在 $\theta=c_{\xi,n}$ 中选两个高于 $\xi$ 的 $\Sigma_n$ 初等下层。由向下传递，它们都满足 $P_\xi$。又由引理 A，$Q_{\xi,n+1}$ 中的下端满足 $C_n$。因此

$$
s_{\xi,n}<t_{\xi,n}<c_{\xi,n}\le s_{\xi,n+1}.
$$

令 $z=\sup_n c_{\xi,n}$。对每个 $t<z$ 及 $n$，取足够大的 $m\ge n$，在 $c_{\xi,m}$ 下选出两个大于 $t,\xi$ 的 $\Sigma_m$ 初等下层，说明 $P_{\xi+1}(z)$。反过来，在 $c_{\xi+1,0}$ 之下有 $Q_{\xi,n+1}$ 的一对端点，它的下端满足 $C_n$。于是

$$
\boxed{\sup_n c_{\xi,n}=c_{\xi+1,0}<g}
$$

若用不加高度限制的 $r_\xi=\min\{\theta:P_\xi(\theta)\}$，则 $r_1=D$，$r_{\xi+1}>r_\xi$，而对非零极限 $\lambda<g$ 有 $r_\lambda=\sup_{\xi<\lambda}r_\xi$。前者由端点必须先满足 $P_\xi$ 推出，后者由闭性和取交推出。特别地，$r_\xi\ge\xi$，故每个后继轮的 $r_{\xi+1}=c_{\xi+1,0}$。在可能出现 $r_\lambda=\lambda$ 的极限轮，$c_{\lambda,0}$ 取的是下一个点。

## 5　用实数检验层级

用 $N_{\Gamma}(\theta)$ 表示在 $L_\theta$ 上没有新 $\Gamma$ 实数。以下只对 $P_\xi(\theta)$、$0<\xi<g$、$\xi<\theta\le g$ 工作。此时 $\theta$ 是容许层的极限，且 $L_\theta$ 中每个非空集合都可以由 $\omega$ 满射到。

后一事实也可以直接从 gap 的定义和经典编码引理看出。每个 $\omega<\eta<\theta$ 都还没到首个 gap，$L_\eta$ 有实数副本，连同同构可在 $L_{\eta+2}$ 中取得。给定 $x\in L_\theta$，取包含 $x$ 的较低层并用其枚举，可得所需满射。具体编码见文末 Soto Quintanilla 的引理 1.14 和 1.16。

### 无界多个初等下层与实数定义

$$
\boxed{C_k(\theta)\quad\Longleftrightarrow\quad N_{\Sigma_k}(\theta)}
\qquad(k\ge1).
$$

从左到右，只要选择包含参数的 $a\prec_k\theta$，在 $L_{a+1}$ 即可得到该实数。

逆向对 $k$ 归纳。若 $k>1$，由归纳假设已有 $C_{k-1}(\theta)$。对任意 $t<\theta$，在 $L_\theta$ 中从 $t,\omega$ 和所有自然数出发，对各阶 $j\le k$ 的存在式取统一的部分 Skolem 函数，始终取 $<_L$ 最小的见证。令 $H$ 为所有有值的有限项组成的闭包。

这里有两个细节。

1. **项求值的图是 $\Sigma_k$。** 给定项编码 $i$，把“项的值是 $y$”记作 $F(i)=y$。当 $k=1$，可用足够大的集合层 $L_u$ 和它的计算表验证有限次求值，有界内核绝对，$<_L$ 的初段不会漏掉更小见证。当 $k>1$，要求这个 $u$ 另满足 $u\prec_{k-1}\theta$，这是 $\Pi_{k-1}$ 检查。每个见证的 $\Pi_{j-1}$ 内核在该层都正确。任意一次成功的有限求值都能放入这样的层。对 $u$ 和计算表取存在量词，复杂度为 $\Sigma_k$。这里仅用成功求值的图，不要求判断一个任意项是否无值。
2. **闭包是某个 $L_a$。** Skolem 见证准则给出 $H\prec_{\Sigma_k}L_\theta$。对 $x\in H$ 非空，取 $\omega$ 到 $x$ 的满射只需一个 $\Sigma_1$ 见证，所以 $H$ 含有这样的满射。它也包含所有自然数并对函数取值封闭，于是 $x\subseteq H$。因此 $H$ 传递。构造 $L_\eta$ 的计算及“存在 $\eta$ 使 $x\in L_\eta$”都可用 $\Sigma_1$ 见证，故 $H=L_a$，其中 $a=H\cap\mathrm{Ord}$。

如果 $H=L_\theta$，则

$$
X=\{i\in\omega:\exists y\ (F(i)=y\land i\notin y)\}
$$

是一个新的 $\Sigma_k$ 实数。若 $X\in L_\theta$，取 $F(i)=X$ 立即矛盾。故 $H$ 只能是真子层，且 $t\in H$，这给出 $t<a\prec_k\theta$。

由此还可把第 4 节的后继步完全改写成有关实数的条件。对 $\xi<\theta\le g$、$\xi\ge1$，

$$
\begin{aligned}
P_{\xi+1}(\theta)\quad\Longleftrightarrow\quad
&\forall t<\theta\ \forall n\ge1\ \exists u\\
&\big(\max(t,\xi)<u<\theta\land P_\xi(u)\land N_{\Sigma_n}(u)\big).
\end{aligned}
$$

正向用高一阶稳定对的下端和引理 A。反向在 $u$ 下取两个 $\Sigma_n$ 初等下层并向下传递 $P_\xi$。

## 6　严格分离与对角实数

定义

$$
d_{\xi,n}=\min\{\theta>\xi:P_\xi(\theta)\land N_{\Delta_n}(\theta)\}.
$$

第 5 节已给出 $c_{\xi,n}$ 的实数刻画。还须证明两个位置的严格性。

### 在稳定下端之前，已经没有新 $\Delta_n$ 实数

取 $(a,b)\in Q_{\xi,n}$。设 $\varphi(i,p),\psi(i,p)$ 为两个 $\Sigma_n$ 公式，在 $L_a$ 上分别定义 $X\subseteq\omega$ 及其补集。于是 $X\in L_{a+1}\subseteq L_b$。

在 $L_b$ 中，可以断言存在实数 $x$ 和包含 $\omega,p$ 的集合层 $L_u$，满足

$$
\forall i\in\omega\
\big((i\in x\to L_u\models\varphi(i,p))\land
(i\notin x\to L_u\models\psi(i,p))\big).
$$

当 $n>1$ 时再要求 $L_u\prec_{\Sigma_{n-1}}V$。由 $u=a,x=X$ 见证。这里集合层的检验使用计算表，额外的初等性检验是 $\Pi_{n-1}$，故整个存在断言为 $\Sigma_n$。把它反射到 $L_a$。其中 $L_u$ 所报的肯定结果都在 $L_a$ 中成立，因为 $\Sigma_n$ 公式的存在见证后面只剩 $\Pi_{n-1}$ 内核，$n=1$ 时用有界绝对性。由互补性，反射所得的 $x$ 必等于 $X$。于是 $N_{\Delta_n}(a)$。

最后再反射一次。$L_b$ 中有 $\theta>\xi$ 满足 $P_\xi(\theta)$ 和 $N_{\Delta_n}(\theta)$，见证就是 $a$。这一次两项都是针对集合层的检查。后一项只需枚举公式对及参数，利用该层的满足关系检验互补性和是否有内部实数代表。整个存在断言为 $\Sigma_1$，而 $b$ 是容许序数的极限，确实包含所需计算表。故在 $a$ 以下已经有合格的 $\theta$。取最小下端，得到

$$
d_{\xi,n}<s_{\xi,n}.
$$

### 为什么 $c_{\xi,k}$ 一定产生新 $\Delta_{k+1}$ 实数

设 $\theta=c_{\xi,k}$，其中 $k\ge1$。考虑

$$
E=\{a:\xi<a\prec_k\theta\}.
$$

它在 $\theta$ 中无界，且**序型恰好是 $\omega$**。若有低于 $\theta$ 的聚点 $\lambda$，则由初等链取并，$\lambda\prec_k\theta$。同时 $E\cap\lambda$ 的成员对 $L_\lambda$ 也保持 $\Sigma_k$ 初等，故 $C_k(\lambda)$。向下传递又给出 $P_\xi(\lambda)$，这与 $\theta$ 的最小性矛盾。因此递增取前 $\omega$ 个点就已经共尾。

令 $a_i$ 为 $E$ 中从 $0$ 编号的第 $i$ 项。关系 $a\prec_k\theta$ 在 $L_\theta$ 里为 $\Pi_k$。用一张有限表列出从第一项到 $a_i$ 的所有点，并检查中间没有遗漏，得到 $\Sigma_{k+1}$ 的取值关系。这里有限表上的肯定检查为 $\Pi_k$，区间内排除其他点为有界全称作用在 $\Sigma_k$ 上。若使用前束写法，$C_k(\theta)$ 给出所需的 $\Sigma_k$ 收集，具体地，取一个包含输入集和参数的初等下层，便可用该层统一收集见证。由枚举全定义且唯一，取值关系也是 $\Delta_{k+1}$。

对每个 $i$ 用 $<_L$ 选最早的满射 $f_i:\omega\to L_{a_i}$。给定 $a_i$，用一个足够大的构造层和其良序验证最早性，所需关系为 $\Delta_1$。不要求整个共尾序列在 $L_\theta$ 里成为集合。取固定的自然数配对函数，定义

$$
\boxed{X=\{\langle i,j\rangle:\langle i,j\rangle\notin f_i(j)\}.}
$$

肯定和否定都可通过寻找同一个 $a_i,f_i$ 来判定，所以 $X$ 是 $\Delta_{k+1}$ 的。若 $X\in L_\theta$，取 $i$ 使 $X\in L_{a_i}$，再取 $j$ 使 $f_i(j)=X$，便在 $\langle i,j\rangle$ 上矛盾。

### 起点 $c_{\xi,0}$ 的情形

令 $\theta=c_{\xi,0}$。对每个 $\nu<\xi,n\ge1$，记 $w_{\nu,n}$ 为大于 $\xi$ 且满足 $P_\nu$ 和 $C_n$ 的最小高度。它严格低于 $\theta$，因为可在 $\theta$ 之下选一对高于 $\xi$、满足 $P_\nu$ 的 $\Sigma_{n+1}$ 稳定端点，再用引理 A。

这些 $w_{\nu,n}$ 的上确界就是 $\theta$。事实上它们对两个下标均单调，且对 $n$ 严格递增。在 $w_{\nu,n+1}$ 下取高于 $\xi$ 的 $\Sigma_{n+1}$ 初等下层，由引理 A 和向下传递即得严格性。因此在其上确界之下，给定 $\nu,n$ 和任意高度限制，都可选一个超过限制且两下标足够大的 $w$，再在 $w$ 下取两个初等下层。这说明上确界已满足 $P_\xi$，由最小性即得等号。

在 $L_\theta$ 中，以 $\xi$ 为参数，$(\nu,n)\mapsto w_{\nu,n}$ 的图是 $\Delta_1$ 的，因为最小性只需核对不超过候选高度的计算表。取 $\omega$ 到 $\xi\times\{1,2,\ldots\}$ 的一个内部满射作为参数，便得到 $\Delta_1$ 定义的共尾序列。沿用上面的对角构造就产生了一个新 $\Delta_1$ 实数。

特别地，在 $D=c_{1,0}$，直接用 $w_{0,n}=c_{0,n}$ 即可，甚至不需要参数。KP 有 $\Delta_1$ 分离，故 $D$ 不容许。也可直接看出失败的收集实例。对每个 $n$，在 $L_D$ 内都能找到一对 $\Sigma_n$ 稳定端点及其计算表。若能把这些见证收集在一个集合中，它们的序数坐标就会在 $D$ 下有界，与 $D=\sup_n s_n$ 矛盾。

在本节考虑的这些高度上，$N_{\Delta_1}(\theta)$ 也推出容许性。若有界收集失败，枚举失败实例的非空输入集，为每个输入选 $<_L$ 最早的见证。它们的构造高度必共尾，否则一个较低层就能收集所有见证。这给出全定义的 $\Delta_1$ 共尾枚举，仍可对角化。其余 KP 公理由容许层的极限直接满足。

### 合并不等式

每个 $\Sigma_k$ 定义也属于 $\Delta_{k+1}$，所以第 5 节给出 $d_{\xi,k+1}\ge c_{\xi,k}$。上述对角实数排除了等号，$k=0$ 时直接用最小性和新的 $\Delta_1$ 实数。合并第 4 节得到

$$
\boxed{
c_{\xi,n-1}<d_{\xi,n}<s_{\xi,n}<t_{\xi,n}<c_{\xi,n}
}
\quad(0<\xi<g,\ n\ge1).
$$

## 7　有限条稳定关系与无穷多条

固定同一轮 $\xi>0$ 和同一阶 $n\ge1$。把“有一个下端”换成“有至少 $j$ 个不同的下端”，仍然要求它们共用一个顶层。记

$$
\begin{aligned}
E_n(\theta)&=\{a:\xi<a\prec_n\theta\},\\
t_{\xi,n}^{(j)}&=\min\{\theta>\xi:P_\xi(\theta)
                      \land |E_n(\theta)|\ge j\}
\quad(1\le j\le\omega).
\end{aligned}
$$

由向下传递，这些下端都自动满足 $P_\xi$。于是 $t_{\xi,n}^{(1)}=t_{\xi,n}$。在原来 $t_{\xi,n}$ 和 $c_{\xi,n}$ 之间出现了一整列新高度。

$$
\boxed{
\begin{aligned}
t_{\xi,n}^{(1)}<t_{\xi,n}^{(2)}<\cdots
&<\sup_{1\le j<\omega}t_{\xi,n}^{(j)}\\
&<t_{\xi,n}^{(\omega)}=c_{\xi,n}
\end{aligned}}
$$

**有限步严格增长。** 若一个顶层有 $j+1$ 个这样的下端，取其中最大的一个。其余 $j$ 个对它仍保持 $\Sigma_n$ 初等性，所以它已经可以作第 $j$ 步的顶层。特别地，在首次达到 $j$ 个的高度上，恰好有 $j$ 个。

**无穷多个就够了。** 若某个顶层有无穷多个这样的下端，取其中前 $\omega$ 个的上确界 $\lambda$。这串下端彼此 $\Sigma_n$ 初等，故 $C_n(\lambda)$。由闭性 $P_\xi(\lambda)$，因而 $c_{\xi,n}\le\lambda$。反向由 $C_n$ 直接得到。

**两个极限为何不同。** 令 $c=c_{\xi,n}$。每个有限 $j$ 的要求在 $c$ 以下已经实现，只需取 $E_n(c)$ 的前 $j+1$ 个点，以最后一个为顶层。$L_c$ 满足 KP，因为对任意输入集和参数，选取一个包含它们的 $\Sigma_1$ 初等下层，就能用该层收集有界公式的所有所需见证。现在对 $j\in\omega$ 作一次 $\Sigma_1$ 收集，把有限配置连同计算表全部收集起来。所有顶层便有一个严格小于 $c$ 的共同界。

同样的理由说明 $\sup_{1\le j<\omega}t_{\xi,n}^{(j)}$ 不容许。它本身满足 $P_\xi$，但若它容许，对全部有限配置做收集，就会在这个上确界以下找到更小的共同界。这给出了一个很直接的例子，说明“每个有限长度都有见证”与“有一条无穷链”在这里确实有不同的最小高度。

## 8　从上方看还隔了多远

取 $h_n=\min\{a:a\prec_n g\}$。由引理 A，$C_n(h_{n+1})$，在 $h_{n+1}$ 下选一个 $\Sigma_n$ 初等下层，再复合到 $g$，即知 $h_n<h_{n+1}$。又因 $h_n\prec_n h_{n+1}$，第 1 节表明 $\sup_n h_n=g$。

对每个 $\xi<h_1$，把 $P_\xi(g)$ 沿 $h_1\prec_1 g$ 向下传递，得 $P_\xi(h_1)$。因 $h_1$ 是极限，还能用 $P_{\xi+1}(h_1)$ 在它以下找到满足 $P_\xi$ 和 $C_n$ 的高度。因此

$$
D< c_{2,0}<c_{3,0}<\cdots
< c_{\omega,0}< h_1<h_2<\cdots,\qquad
\sup_n h_n=g .
$$

这里 $c_{\omega,0}=\sup_{m\ge1}c_{m,0}$。实际上 $r_{h_1}=h_1$，因为 $h_1$ 满足所有更早轮次的条件，而 $r_\xi\ge\xi$。这也说明超限迭代时为什么要区分 $r_\xi$ 和 $c_{\xi,0}$。

**一个量词次序的检验。** 只要求同一个顶层 $\theta$ 对每个 $n$ 各有一个 $a_n\prec_n\theta$，不要求下端无界，最小的 $\theta$ 也已经是 $g$。在该 $\theta$ 下分别取最小的 $a_n$，与 $h_n$ 相同的论证使它们严格递增并形成升阶链，所以 $g\le\sup_n a_n\le\theta$。孤立地有任意高阶稳定对，与共用顶层之间的差别，正是这些中间层级出现的地方。

## 依据与范围

- [Martín Soto Quintanilla, *The real numbers in inner models of set theory*](https://arxiv.org/pdf/2206.10754#page=15)，引理 1.14、1.16 及[定理 1.23](https://arxiv.org/pdf/2206.10754#page=19)。用于实数编码与 Marek–Srebrny 的 gap 起点刻画。
- [Paul-Elliot Anglès d’Auriac, *Infinite Computations in Algorithmic Randomness and Reverse Mathematics*](https://theses.fr/2019PESC0061/abes#page=79)，第 II.2.5 节，特别是命题 II.35。用于固定阶初等性的公式复杂度。
- [Jayde S. Massmann, *Recursive Analogues of Shrewdness and Subtlety, with Applications to Fine Structure*](https://jsmassmann.github.io/papers/RecAnalogue/Recursive_Analogues_of_Shrewdness_and_Subtlety__with_Applications_to_Fine_Structure.pdf#page=4)，第 2 节及定理 2.8。可对照非投射性和固定阶稳定链的关系。

这里的 $P_\xi$ 及四种最小值是为本问题引入的记号，分离和迭代关系由上文推导。比较对象是实际的构造层高度。这些不等式本身不提供相应理论的证明论序数等式，也不声称列出了区间中的所有自然层级。

