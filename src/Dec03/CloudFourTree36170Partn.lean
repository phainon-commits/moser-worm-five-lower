import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36170
def cn0 : Cut := ⟨36170,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨4616709873883712,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨65239959173477574,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2200924990566649,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done (.branch (2,0) .done (.branch (1,0) .done .done))))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨36170,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨2068761058865142,[0, 9, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3986629048244033,[0, 9, 7, 1, 11, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨4507456726264158,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨61494747204554601,[0, 9, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done (.branch (2,0) .done (.branch (2,3) .done .done))))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨36170,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
theorem splitn : WormCoverage.split cn.box 2 (5305678314021330) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (5305678314021330) splitn arean0 arean1
end FifthStrict.CloudFourTree36170
