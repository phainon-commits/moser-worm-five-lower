import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14313
def cn1 : Cut := ⟨14313,[(62489100142917890,63668139768255964),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(16658142859399078,16998104958570488),(-7534522176590841,-6996342021120067),(7819128280942424,8159090380113834),(-9149062643003164,-8610882487532389),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨11653568882978557,[0, 2, 10, 3, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7278108406019119,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨8293341612435180,[0, 9, 8, 3, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 2 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨12351290965472895,[0, 9, 7, 8, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19733267006694635,[0, 9, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨12748017164327548,[0, 9, 7, 8, 10, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
end FifthStrict.CloudFourTree14313
