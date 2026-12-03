import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree00004
def cn : Cut := ⟨4,[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-16318180760227671,-10878787173485114),(1946593388954140,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,14358598269372253),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def fn : AnnotatedLeaf := [⟨⟨34119573024446293,[7, 0, 2, 10, 1, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨485482346795128,[9, 8, 10, 1, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37452538666686514,[9, 8, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree00004
