import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36999
def cn0 : Cut := ⟨36999,[(71232063598742005,71355590902807024),(344604553604916212,344869090411386463),(3886116453789807,7074237752028440),(-16318180760227671,-14958332363542032),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨11111487661828188,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1071905278132559,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨360785671991659,[4, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15812460821488725,[4, 0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨43700954604486803,[2, 7, 10, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := (.branch (2,3) (.branch (0,0) .done (.branch (1,0) .done .done)) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨36999,[(71232063598742005,71355590902807024),(344604553604916212,344869090411386463),(3886116453789807,7074237752028440),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-14958332363542032),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨2038487215690098,[6, 2, 7, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6423821168309675,[6, 2, 1, 8, 4, 0, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4370469623876191,[0, 6, 2, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨25105282136697726,[6, 2, 7, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2427786438319836,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21307879785364402,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10383867669670005,[6, 2, 7, 10, 1, 11, 3, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩]
def tn10 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done .done) .done)
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨36999,[(71232063598742005,71355590902807024),(344604553604916212,344869090411386463),(3886116453789807,7074237752028440),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨6108899565929683,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11609009812657210,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1089286217243567,[4, 0, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14346411586491770,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15482400780342813,[4, 0, 9, 6, 2, 7, 1, 11, 3, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3463671632510852,[2, 7, 10, 1, 11, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2888830735496242,[0, 6, 2, 1, 11, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17069083707255796,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def tn11 : CornerProof.Search := (.branch (2,3) (.branch (0,1) (.branch (0,0) .done .done) .done) .done)
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨36999,[(71232063598742005,71355590902807024),(344604553604916212,344869090411386463),(3886116453789807,7074237752028440),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 5 (-14958332363542032) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 5 (-14958332363542032) splitn1 arean10 arean11
def cn : Cut := ⟨36999,[(71232063598742005,71355590902807024),(344604553604916212,344869090411386463),(3886116453789807,7074237752028440),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 3 (-14958332363542032) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (-14958332363542032) splitn arean0 arean1
end FifthStrict.CloudFourTree36999
