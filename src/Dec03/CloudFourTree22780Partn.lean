import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22780
def cn : Cut := ⟨22780,[(61899580330248853,62489100142917890),(312150740808254927,312592880667756704),(5305678314021330,5747818173523107),(16318180760227669,16488161809813373),(-6996342021120067,-6727251943384680),(7989109330528129,8159090380113834),(-11032693187150874,-10763603109415486),(2379734694199868,2549715743785573),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨36194034881925725,[0, 9, 2, 10, 3, 5, 12]⟩,.terminal⟩,⟨⟨14468574875235946,[0, 9, 7, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨8952259950973090,[0, 9, 2, 10, 1, 11, 5, 12]⟩,.terminal⟩,⟨⟨12442724329793172,[0, 9, 6, 7, 10, 1, 11, 4, 12]⟩,(.rotate 8 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22780
