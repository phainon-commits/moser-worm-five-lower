import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22781
def cn : Cut := ⟨22781,[(61899580330248853,62489100142917890),(312150740808254927,313035020527258482),(5305678314021330,5747818173523107),(16488161809813373,16658142859399078),(-6996342021120067,-6727251943384680),(7989109330528129,8159090380113834),(-11032693187150874,-10763603109415486),(2379734694199868,2549715743785573),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨45456103864391502,[9, 2, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨26601490173536433,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22781
