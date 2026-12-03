import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37056
def cn00 : Cut := ⟨37056,[(61310060517579817,62489100142917890),(311266461089251372,313035020527258482),(4863538454519552,5084608384270441),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,2889677842956982),(-1883630544147711,-1749085505280018)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨17671668172517888,[12, 0, 6, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17719709342279936,[12, 0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16293539909755904,[12, 0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2876018441873920,[12, 0, 9, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1911395106529024,[6, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15585263064971264,[4, 12, 0, 2, 7, 10, 3]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn010 : Cut := ⟨37056,[(61310060517579817,62489100142917890),(311266461089251372,313035020527258482),(5084608384270441,5305678314021330),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,2804687318164130),(-1883630544147711,-1749085505280018)]⟩
def fn010 : AnnotatedLeaf := [⟨⟨30066085182021612,[12, 0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨14851069069583536,[6, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10832760322409638,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9338578484820920,[12, 0, 6, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5936492842900355,[12, 0, 9, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1032608136191875,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn010 : CornerProof.Search := .done
theorem checkn010 : CornerKernel.rawCheck fn010 tn010 cn010.box = true := by decide +kernel
theorem arean010 : StrictCut cn010 := physical cn010 fn010 tn010 checkn010
def cn011 : Cut := ⟨37056,[(61310060517579817,62489100142917890),(311266461089251372,313035020527258482),(5084608384270441,5305678314021330),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2804687318164130,2889677842956982),(-1883630544147711,-1749085505280018)]⟩
def fn011 : AnnotatedLeaf := [⟨⟨17671668172517888,[12, 0, 6, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17719709342279936,[12, 0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16293539909755904,[12, 0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2876018441873920,[12, 0, 9, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1911395106529024,[6, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15585263064971264,[4, 12, 0, 2, 7, 10, 3]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩]
def tn011 : CornerProof.Search := .done
theorem checkn011 : CornerKernel.rawCheck fn011 tn011 cn011.box = true := by decide +kernel
theorem arean011 : StrictCut cn011 := physical cn011 fn011 tn011 checkn011
def cn01 : Cut := ⟨37056,[(61310060517579817,62489100142917890),(311266461089251372,313035020527258482),(5084608384270441,5305678314021330),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,2889677842956982),(-1883630544147711,-1749085505280018)]⟩
theorem splitn01 : WormCoverage.split cn01.box 7 (2804687318164130) = some (cn010.box,cn011.box) := by decide +kernel
theorem arean01 : StrictCut cn01 :=
  CloudFourSplit.join cn01 cn010 cn011 7 (2804687318164130) splitn01 arean010 arean011
def cn0 : Cut := ⟨37056,[(61310060517579817,62489100142917890),(311266461089251372,313035020527258482),(4863538454519552,5305678314021330),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,2889677842956982),(-1883630544147711,-1749085505280018)]⟩
theorem splitn0 : WormCoverage.split cn0.box 2 (5084608384270441) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 2 (5084608384270441) splitn0 arean00 arean01
def cn10 : Cut := ⟨37056,[(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(4863538454519552,5084608384270441),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,2889677842956982),(-1883630544147711,-1749085505280018)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨17671668172517888,[12, 0, 6, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17719709342279936,[12, 0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16293539909755904,[12, 0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2876018441873920,[12, 0, 9, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1911395106529024,[6, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15585263064971264,[4, 12, 0, 2, 7, 10, 3]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn110 : Cut := ⟨37056,[(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(5084608384270441,5305678314021330),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,2804687318164130),(-1883630544147711,-1749085505280018)]⟩
def fn110 : AnnotatedLeaf := [⟨⟨29614737120439713,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21936409207958520,[12, 0, 9, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17962772557750844,[0, 6, 2, 7, 10, 1, 3, 11, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1554454104026293,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨989221047752566,[0, 9, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def tn110 : CornerProof.Search := .done
theorem checkn110 : CornerKernel.rawCheck fn110 tn110 cn110.box = true := by decide +kernel
theorem arean110 : StrictCut cn110 := physical cn110 fn110 tn110 checkn110
def cn111 : Cut := ⟨37056,[(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(5084608384270441,5305678314021330),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2804687318164130,2889677842956982),(-1883630544147711,-1749085505280018)]⟩
def fn111 : AnnotatedLeaf := [⟨⟨17671668172517888,[12, 0, 6, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17719709342279936,[12, 0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16293539909755904,[12, 0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2876018441873920,[12, 0, 9, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1911395106529024,[6, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15585263064971264,[4, 12, 0, 2, 7, 10, 3]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩]
def tn111 : CornerProof.Search := .done
theorem checkn111 : CornerKernel.rawCheck fn111 tn111 cn111.box = true := by decide +kernel
theorem arean111 : StrictCut cn111 := physical cn111 fn111 tn111 checkn111
def cn11 : Cut := ⟨37056,[(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(5084608384270441,5305678314021330),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,2889677842956982),(-1883630544147711,-1749085505280018)]⟩
theorem splitn11 : WormCoverage.split cn11.box 7 (2804687318164130) = some (cn110.box,cn111.box) := by decide +kernel
theorem arean11 : StrictCut cn11 :=
  CloudFourSplit.join cn11 cn110 cn111 7 (2804687318164130) splitn11 arean110 arean111
def cn1 : Cut := ⟨37056,[(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(4863538454519552,5305678314021330),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,2889677842956982),(-1883630544147711,-1749085505280018)]⟩
theorem splitn1 : WormCoverage.split cn1.box 2 (5084608384270441) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 2 (5084608384270441) splitn1 arean10 arean11
def cn : Cut := ⟨37056,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(4863538454519552,5305678314021330),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,2889677842956982),(-1883630544147711,-1749085505280018)]⟩
theorem splitn : WormCoverage.split cn.box 0 (62489100142917890) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 0 (62489100142917890) splitn arean0 arean1
end FifthStrict.CloudFourTree37056
