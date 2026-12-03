import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14390
def cn0 : Cut := ⟨14390,[(61310060517579817,62489100142917890),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6458161865649292),(7819128280942424,8159090380113834),(-9149062643003164,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨14390,[(61310060517579817,62489100142917890),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(16658142859399078,16998104958570488),(-6996342021120067,-6458161865649292),(7819128280942424,8159090380113834),(-9149062643003164,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨7900452904911995,[0, 8, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨12705256806183138,[0, 8, 3, 6, 12]⟩,.terminal⟩,⟨⟨2754442532870802,[0, 2, 10, 3, 1, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14140766577328527,[0, 9, 8, 10, 3, 1, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1679987640888399,[0, 9, 7, 8, 10, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨27380900707102117,[0, 9, 8, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5495786868642955,[0, 9, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) (.branch (0,1) (.branch (2,0) .done .done) .done) .done))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨14390,[(61310060517579817,62489100142917890),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7819128280942424,8159090380113834),(-9149062643003164,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
theorem splitn : WormCoverage.split cn.box 3 (16658142859399078) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (16658142859399078) splitn arean0 arean1
end FifthStrict.CloudFourTree14390
