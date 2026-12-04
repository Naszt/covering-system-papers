# September 6, 2026 manuscript

English | [简体中文](README_CN.md)

[Original Chinese manuscript (49 pages)](<覆盖系统-26-9-6.pdf>) · [Original OTS receipt](<覆盖系统-26-9-6.pdf.ots>) · [Upgraded OTS receipt](<覆盖系统-26-9-6.pdf.upgraded.ots>) · [Results and page references](../README.md#main-results)

The original PDF is 5,842,152 bytes. Its SHA-256 digest is

~~~text
095296454c2327e11fa093d4d5abc13f3e36b27ca9c97bf5e6f880894b1715f9
~~~

The original receipt preserves the calendar commitment. The upgraded receipt connects the same digest to Bitcoin block **965788**, with a block header timestamp of **2026-09-06 14:53:00 UTC** (22:53:00 in Beijing). [Block record](https://blockstream.info/block/0000000000000000000112e4926de1f48b3aa098754780f17bdec7c020884a4d)

## Independent verification

1. Download the original PDF and upgraded receipt, keeping the filenames.
2. Open the receipt on the verification page and supply the original PDF when prompted. Check the reported block height. [OpenTimestamps](https://opentimestamps.org/)
3. Open the cited PDF page to check the mathematical content and attribution. For example, page 15 credits Bijiachen with the minimum-modulus 44 construction, and page 19 describes the replacements in Owens’s construction. [Results and page references](../README.md#main-results)

With the official command-line client and a synced Bitcoin Core node, run the following command next to the downloaded files. [OpenTimestamps client](https://github.com/opentimestamps/opentimestamps-client)

~~~sh
ots verify -f "覆盖系统-26-9-6.pdf" "覆盖系统-26-9-6.pdf.upgraded.ots"
~~~

We recomputed the PDF digest and the hash path in the upgraded receipt, and cross-checked the block header and Merkle root against Blockstream and mempool.space. This check used those sources’ reports of the main chain. The timestamp anchors the file bytes. The manuscript’s page references establish what the file contains and whom it credits.

## Comparison with later public work

- **Integer covering of minimum modulus $44$.** The archived manuscript contains a construction attaining the same minimum modulus as the September 29, 2026 version cited here. The patch relative to Owens’s modulus $42$ construction has been checked. The absolute transcription still inherits positions that need checking in the modulus $42$ input. [MacKenzie’s dated version](https://github.com/gr-mk/covering-minimum-modulus-44/commit/c9042100381449bc8b02f9f80cdbfcffae97cab9)
- **Existence over polynomial rings.** The archived manuscript gives the same two ranges as Mackay’s November 26, 2026 paper, with existence for $q\le5$ and nonexistence for $q\ge13$ among prime powers. Azlin’s work already supplies existence for $q=2$. The degree restriction over the binary field is on pages 23–24 of the archived manuscript. The proof for $q=11$ was completed after the timestamp. [Mackay, arXiv v1](https://arxiv.org/abs/2611.36325v1)
- **Covering multiplicity.** The November 26, 2026 paper of Balister and Mackay gives a stronger asymptotic with a $\log\log s$ term for the integers and treats integer and $S$-integer rings in global fields. Pages 2 and 45–49 record the general branching-spectrum theorem and the leading term for the integers. [Balister and Mackay, arXiv v1](https://arxiv.org/abs/2611.36338v1)

The two remaining maximal real cyclotomic integer rings were also settled after the timestamp. The comparisons refer to specific dated versions. Naszt maintains this repository. The archived manuscript consists of research notes circulated here without peer review. AI assisted in editing the accompanying documentation.
