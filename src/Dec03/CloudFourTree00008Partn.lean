import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree00008
def cn : Cut := ⟨8,[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-10878787173485114,-5439393586742557),(1212343799530224,6164413318946155),(-21757574346970227,-16318180760227671),(8610882487532388,12230504050827558),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def fn : AnnotatedLeaf := [⟨⟨12601303698176552,[7, 9, 2, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨21407747244529701,[9, 8, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨38048543095221682,[7, 0, 2, 10, 1, 4]⟩,.terminal⟩]
def tn : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (2,3) .done (.branch (0,0) .done .done))))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree00008
