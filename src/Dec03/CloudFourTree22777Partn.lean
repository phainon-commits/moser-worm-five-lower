import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22777
def cn : Cut := ⟨22777,[(61899580330248853,62489100142917890),(312150740808254927,313035020527258482),(5305678314021330,5747818173523107),(16488161809813373,16658142859399078),(-6996342021120067,-6727251943384680),(7989109330528129,8159090380113834),(-11301783264886261,-11032693187150874),(2549715743785573,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨16342110062059239,[0, 9, 6, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27169229335718653,[0, 9, 2, 10, 3, 11, 5, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨6534118489566492,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11145132422203275,[0, 9, 6, 7, 10, 3, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10867003728380275,[0, 9, 6, 7, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def tn : CornerProof.Search := (.branch (0,0) (.branch (2,3) .done .done) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22777
