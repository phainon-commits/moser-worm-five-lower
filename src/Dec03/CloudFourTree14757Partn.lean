import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14757
def cn0 : Cut := ⟨14757,[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨25085549427695533,[0, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25002261369396418,[0, 9, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21969783240835983,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨14757,[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨13579633988486445,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨12254389413868873,[0, 9, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨1984828085099387,[0, 2, 10, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨36192465395469985,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8046277155003243,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done (.branch (1,1) .done (.branch (0,0) .done .done))) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨14757,[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 3 (15638256561884849) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (15638256561884849) splitn arean0 arean1
end FifthStrict.CloudFourTree14757
