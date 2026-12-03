import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15218
def cn0 : Cut := ⟨15218,[(71067360526655314,71355590902807024),(344869090411386463,344892783981067922),(3597886077638097,3886116453789807),(-13647261152147355,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-14958332363542032),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨15129927096291090,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨29264038492157757,[5, 0, 9, 6, 2, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨27663628449479088,[4, 0, 6, 2, 1, 11, 3]⟩,(.rotate 2 .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨15218,[(71067360526655314,71355590902807024),(344869090411386463,344892783981067922),(3597886077638097,3886116453789807),(-13647261152147355,-13598483966856393),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨3077324325131443,[4, 0, 9, 6, 2, 7, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3199535157541274,[6, 2, 7, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3808621714927626,[12, 0, 9, 6, 2, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28505522023996132,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7766181360642472,[6, 2, 7, 1, 11, 8, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨16263014186808172,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9437395268880814,[0, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (0,1) .done .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨15218,[(71067360526655314,71355590902807024),(344869090411386463,344892783981067922),(3597886077638097,3886116453789807),(-13647261152147355,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-14958332363542032) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-14958332363542032) splitn arean0 arean1
end FifthStrict.CloudFourTree15218
