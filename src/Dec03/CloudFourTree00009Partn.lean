import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree00009
def cn : Cut := ⟨9,[(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8068419949247941),(-21757574346970227,-16318180760227671),(3814797483082240,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def fn : AnnotatedLeaf := [⟨⟨72057594037927936,[8, 1, 11, 6, 4, 7, 9]⟩,.terminal⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree00009
