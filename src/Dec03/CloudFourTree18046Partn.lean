import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree18046
def cn : Cut := ⟨18046,[(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 1, 4, 7, 0]⟩,.terminal⟩]
def tn : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) (.branch (0,0) .done .done) .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree18046
