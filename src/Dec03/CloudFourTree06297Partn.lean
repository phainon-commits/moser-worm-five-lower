import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree06297
def cn : Cut := ⟨6297,[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11839963420357035,-11301783264886261),(-19037877553598949,-16318180760227671),(-14632796149661018,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-89504899282331)]⟩
def fn : AnnotatedLeaf := [⟨⟨39084645849879214,[4, 0, 8, 2, 5, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6098877758212311,[2, 5, 10, 1, 12, 0, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26874070429836409,[2, 5, 10, 1, 12, 0, 9, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree06297
