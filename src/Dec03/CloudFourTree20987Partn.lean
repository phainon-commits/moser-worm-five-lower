import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree20987
def cn0 : Cut := ⟨20987,[(0,4716158501352293),(84890853024341283,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-16318180760227671,-8159090380113836),(2973226754250115,12916323731298582),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨6353998716003389,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15323450086735003,[0, 2, 5, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨1545044590354992,[0, 9, 10, 1, 11, 6, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11949656899984096,[0, 2, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36885443744850453,[0, 2, 5, 10, 1, 11, 6, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨20987,[(0,4716158501352293),(84890853024341283,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-8159090380113836,0),(2973226754250115,7944775242774348),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨6353998716003389,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15323450086735003,[0, 2, 5, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨1545044590354992,[0, 9, 10, 1, 11, 6, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11949656899984096,[0, 2, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36885443744850453,[0, 2, 5, 10, 1, 11, 6, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done .done))
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨20987,[(0,4716158501352293),(84890853024341283,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-8159090380113836,0),(7944775242774348,12916323731298582),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨7617194696676123,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18369802694715697,[0, 2, 5, 10, 1, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1852204570035343,[0, 9, 10, 1, 11, 6, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨44218392076500771,[0, 2, 5, 10, 1, 11, 6, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (2,1) .done (.branch (1,1) (.branch (2,0) (.branch (0,3) .done .done) .done) .done))))
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨20987,[(0,4716158501352293),(84890853024341283,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-8159090380113836,0),(2973226754250115,12916323731298582),(0,2719696793371278),(-4305441243766195,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 6 (7944775242774348) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 6 (7944775242774348) splitn1 arean10 arean11
def cn : Cut := ⟨20987,[(0,4716158501352293),(84890853024341283,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-16318180760227671,0),(2973226754250115,12916323731298582),(0,2719696793371278),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-8159090380113836) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-8159090380113836) splitn arean0 arean1
end FifthStrict.CloudFourTree20987
