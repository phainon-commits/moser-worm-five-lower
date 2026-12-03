import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36993
def cn0 : Cut := ⟨36993,[(71190887830720333,71232063598742005),(344604553604916212,344728080908981231),(3597886077638097,3886116453789807),(-13647261152147355,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-14958332363542032),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨15182939075538247,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨28745130212788929,[0, 9, 6, 2, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28129524749600759,[4, 0, 6, 2, 1, 11, 3]⟩,(.rotate 2 .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨36993,[(71190887830720333,71232063598742005),(344604553604916212,344728080908981231),(3597886077638097,3886116453789807),(-13647261152147355,-13598483966856393),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨284282268801061,[6, 2, 7, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨3606659991001474,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨7548831309106128,[6, 2, 10, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨17511433854477701,[4, 0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21559552462008584,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2841667676834630,[0, 6, 2, 7, 1, 3, 12]⟩,.terminal⟩,⟨⟨6758128845360841,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11947037630337512,[4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩]
def tn1 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done (.branch (1,0) (.branch (2,3) (.branch (0,3) .done .done) .done) (.branch (0,3) (.branch (2,1) (.branch (0,0) .done .done) .done) .done))) (.branch (2,0) .done (.branch (1,3) .done (.branch (2,3) (.branch (1,0) (.branch (0,3) .done .done) .done) .done))))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨36993,[(71190887830720333,71232063598742005),(344604553604916212,344728080908981231),(3597886077638097,3886116453789807),(-13647261152147355,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-14958332363542032) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-14958332363542032) splitn arean0 arean1
end FifthStrict.CloudFourTree36993
