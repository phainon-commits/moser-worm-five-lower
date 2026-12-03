import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree18807
def cn : Cut := ⟨18807,[(16506554754733027,18864634005409174),(431528502873734856,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def fn : AnnotatedLeaf := [⟨⟨934632184524079,[8, 0, 2, 1, 11]⟩,.terminal⟩,⟨⟨2645151021871607,[8, 0, 2, 1, 11, 7]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4636273932291058,[4, 0, 2, 6, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨3014114555776206,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨60827422343464983,[4, 0, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (0,3) (.branch (1,0) (.branch (0,1) .done .done) .done) .done)) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree18807
