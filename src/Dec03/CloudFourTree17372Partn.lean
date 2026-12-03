import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree17372
def cn0 : Cut := ⟨17372,[(16506554754733027,18864634005409174),(113187804032455044,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,14610196726442903),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨2226235508702848,[0, 9, 10, 1, 3, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19875763977647914,[0, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨1074579407504901,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨48881015144072272,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (0,0) .done .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨17372,[(16506554754733027,18864634005409174),(113187804032455044,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,14610196726442903),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨2226235508702848,[0, 9, 10, 1, 3, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19875763977647914,[0, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨1074579407504901,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨48881015144072272,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (0,0) (.branch (0,1) (.branch (0,3) .done .done) .done) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨17372,[(16506554754733027,18864634005409174),(113187804032455044,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,14610196726442903),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 5 (5439393586742556) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (5439393586742556) splitn arean0 arean1
end FifthStrict.CloudFourTree17372
