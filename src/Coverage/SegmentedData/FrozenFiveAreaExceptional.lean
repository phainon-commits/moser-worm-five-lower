import Coverage.SegmentedData.FiveArea_0206_frag00
import Coverage.SegmentedData.FiveArea_0206_frag01
import Coverage.SegmentedData.FiveArea_0206_frag02
import Coverage.SegmentedData.FiveArea_0206_frag03
import Coverage.SegmentedData.FiveArea_0206_frag04
import Coverage.SegmentedData.FiveArea_0206_frag05
import Coverage.SegmentedData.FiveArea_0206_frag06
import Coverage.SegmentedData.FiveArea_0206_frag07
import Coverage.SegmentedData.FiveArea_0206_frag08
import Coverage.SegmentedData.FiveArea_0206_frag09
import Coverage.SegmentedData.FiveArea_0206_frag10
import Coverage.SegmentedData.FiveArea_0206_frag11
import Coverage.SegmentedData.FiveArea_0206_frag12
import Coverage.SegmentedData.FiveArea_0206_frag13
import Coverage.SegmentedData.FiveArea_0206_frag14
import Coverage.SegmentedData.FiveArea_0206_frag15
import Coverage.SegmentedData.FiveArea_0206_frag16
import Coverage.SegmentedData.FiveArea_0206_frag17
import Coverage.SegmentedData.FiveArea_0206_frag18
import Coverage.SegmentedData.FiveArea_0206_frag19
import Coverage.SegmentedData.FiveArea_0206_frag20
import Coverage.SegmentedData.FiveArea_0206_frag21
import Coverage.SegmentedData.FiveArea_0206_frag22
import Coverage.SegmentedData.FiveArea_0206_frag23
import Coverage.SegmentedData.FiveArea_0206_frag24
import Coverage.SegmentedData.FiveArea_0206_frag25
import Coverage.SegmentedData.FiveArea_0206_frag26
import Coverage.SegmentedData.FiveArea_0206_frag27
import Coverage.SegmentedData.FiveArea_0206_frag28
import Coverage.SegmentedData.FiveArea_0207_frag00
import Coverage.SegmentedData.FiveArea_0207_frag01
import Coverage.SegmentedData.FiveArea_0207_frag02
import Coverage.SegmentedData.FiveArea_0207_frag03
import Coverage.SegmentedData.FiveArea_0207_frag04
import Coverage.SegmentedData.FiveArea_0207_frag05
import Coverage.SegmentedData.FiveArea_0207_frag06
import Coverage.SegmentedData.FiveArea_0207_frag07
import Coverage.SegmentedData.FiveArea_0207_frag08
import Coverage.SegmentedData.FiveArea_0207_frag09

namespace WormCoverage
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def FrozenFiveAreaExceptional : List InlineRow :=
  (((((FiveArea_0206_frag00 ++ FiveArea_0206_frag01) ++ (FiveArea_0206_frag02 ++ FiveArea_0206_frag03)) ++ ((FiveArea_0206_frag04 ++ FiveArea_0206_frag05) ++ (FiveArea_0206_frag06 ++ (FiveArea_0206_frag07 ++ FiveArea_0206_frag08)))) ++ (((FiveArea_0206_frag09 ++ FiveArea_0206_frag10) ++ (FiveArea_0206_frag11 ++ (FiveArea_0206_frag12 ++ FiveArea_0206_frag13))) ++ ((FiveArea_0206_frag14 ++ FiveArea_0206_frag15) ++ (FiveArea_0206_frag16 ++ (FiveArea_0206_frag17 ++ FiveArea_0206_frag18))))) ++ ((((FiveArea_0206_frag19 ++ FiveArea_0206_frag20) ++ (FiveArea_0206_frag21 ++ (FiveArea_0206_frag22 ++ FiveArea_0206_frag23))) ++ ((FiveArea_0206_frag24 ++ FiveArea_0206_frag25) ++ (FiveArea_0206_frag26 ++ (FiveArea_0206_frag27 ++ FiveArea_0206_frag28)))) ++ (((FiveArea_0207_frag00 ++ FiveArea_0207_frag01) ++ (FiveArea_0207_frag02 ++ (FiveArea_0207_frag03 ++ FiveArea_0207_frag04))) ++ ((FiveArea_0207_frag05 ++ FiveArea_0207_frag06) ++ (FiveArea_0207_frag07 ++ (FiveArea_0207_frag08 ++ FiveArea_0207_frag09))))))
theorem FrozenFiveAreaExceptional_valid : validInlineRows FrozenFiveAreaExceptional = true := by
  unfold FrozenFiveAreaExceptional
  simp only [inlineRowsAppend, Bool.true_and, FiveArea_0206_frag00_valid, FiveArea_0206_frag01_valid, FiveArea_0206_frag02_valid, FiveArea_0206_frag03_valid, FiveArea_0206_frag04_valid, FiveArea_0206_frag05_valid, FiveArea_0206_frag06_valid, FiveArea_0206_frag07_valid, FiveArea_0206_frag08_valid, FiveArea_0206_frag09_valid, FiveArea_0206_frag10_valid, FiveArea_0206_frag11_valid, FiveArea_0206_frag12_valid, FiveArea_0206_frag13_valid, FiveArea_0206_frag14_valid, FiveArea_0206_frag15_valid, FiveArea_0206_frag16_valid, FiveArea_0206_frag17_valid, FiveArea_0206_frag18_valid, FiveArea_0206_frag19_valid, FiveArea_0206_frag20_valid, FiveArea_0206_frag21_valid, FiveArea_0206_frag22_valid, FiveArea_0206_frag23_valid, FiveArea_0206_frag24_valid, FiveArea_0206_frag25_valid, FiveArea_0206_frag26_valid, FiveArea_0206_frag27_valid, FiveArea_0206_frag28_valid, FiveArea_0207_frag00_valid, FiveArea_0207_frag01_valid, FiveArea_0207_frag02_valid, FiveArea_0207_frag03_valid, FiveArea_0207_frag04_valid, FiveArea_0207_frag05_valid, FiveArea_0207_frag06_valid, FiveArea_0207_frag07_valid, FiveArea_0207_frag08_valid, FiveArea_0207_frag09_valid]

end WormCoverage
