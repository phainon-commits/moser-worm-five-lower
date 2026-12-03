import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22782
def cn : Cut := ⟨22782,[(61899580330248853,62489100142917890),(312150740808254927,313035020527258482),(5305678314021330,5747818173523107),(16488161809813373,16658142859399078),(-6996342021120067,-6727251943384680),(7989109330528129,8159090380113834),(-11032693187150874,-10763603109415486),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨13798705805522269,[9, 2, 10, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨9497867236274409,[0, 9, 2, 10, 3, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨33037034058145382,[0, 9, 2, 10, 3, 4, 12]⟩,.terminal⟩,⟨⟨15723986937985875,[7, 10, 3, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22782
