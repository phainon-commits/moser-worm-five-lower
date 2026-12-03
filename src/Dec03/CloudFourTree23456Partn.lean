import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23456
def cn00 : Cut := ⟨23456,[(62489100142917890,63078619955586927),(208247873825337209,208468943755088098),(4863538454519552,5305678314021330),(16488161809813373,16658142859399078),(-6996342021120067,-6861796982252374),(7649147231356719,7819128280942424),(-9149062643003164,-9014517604135471),(2719696793371278,2889677842956982),(-1883630544147711,-1614540466412324)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨14402832232437760,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨32994457694353664,[11, 6, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7584519983563264,[0, 8, 3, 6, 12]⟩,.terminal⟩,⟨⟨2455077581761792,[0, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14620706545811456,[6, 12, 0, 9, 8, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨23456,[(62489100142917890,63078619955586927),(208247873825337209,208468943755088098),(4863538454519552,5305678314021330),(16488161809813373,16658142859399078),(-6996342021120067,-6861796982252374),(7649147231356719,7819128280942424),(-9014517604135471,-8879972565267777),(2719696793371278,2889677842956982),(-1883630544147711,-1614540466412324)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨14402832232437760,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨32994457694353664,[11, 6, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7584519983563264,[0, 8, 3, 6, 12]⟩,.terminal⟩,⟨⟨2455077581761792,[0, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14620706545811456,[6, 12, 0, 9, 8, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨23456,[(62489100142917890,63078619955586927),(208247873825337209,208468943755088098),(4863538454519552,5305678314021330),(16488161809813373,16658142859399078),(-6996342021120067,-6861796982252374),(7649147231356719,7819128280942424),(-9149062643003164,-8879972565267777),(2719696793371278,2889677842956982),(-1883630544147711,-1614540466412324)]⟩
theorem splitn0 : WormCoverage.split cn0.box 6 (-9014517604135471) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 6 (-9014517604135471) splitn0 arean00 arean01
def cn100 : Cut := ⟨23456,[(62489100142917890,63078619955586927),(208468943755088098,208579478719963542),(4863538454519552,5305678314021330),(16488161809813373,16658142859399078),(-6996342021120067,-6861796982252374),(7649147231356719,7819128280942424),(-9149062643003164,-9014517604135471),(2719696793371278,2889677842956982),(-1883630544147711,-1614540466412324)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨53625913628170382,[0, 9, 7, 2, 8, 10, 3, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10324321192023468,[0, 9, 7, 2, 8, 3, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨4487194904070401,[0, 2, 8, 10, 3, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 2 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨3082135089555214,[0, 2, 8, 10, 3, 11, 6, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩,⟨⟨538029224108471,[0, 2, 8, 10, 1, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def tn100 : CornerProof.Search := .done
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn101 : Cut := ⟨23456,[(62489100142917890,63078619955586927),(208468943755088098,208579478719963542),(4863538454519552,5305678314021330),(16488161809813373,16658142859399078),(-6996342021120067,-6861796982252374),(7649147231356719,7819128280942424),(-9014517604135471,-8879972565267777),(2719696793371278,2889677842956982),(-1883630544147711,-1614540466412324)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨16733724802747192,[0, 9, 8, 10, 1, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨15842679392953214,[0, 9, 2, 8, 10, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨14058889517640488,[0, 9, 7, 2, 8, 3, 6, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12281561429950582,[0, 7, 2, 8, 10, 1, 3, 11, 6, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨9302093967104994,[0, 9, 7, 2, 8, 10, 3, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨3121073410454872,[0, 9, 7, 8, 10, 1, 3, 6, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨506594292407089,[0, 7, 2, 8, 10, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨210977224669505,[0, 2, 8, 10, 1, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def tn101 : CornerProof.Search := .done
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨23456,[(62489100142917890,63078619955586927),(208468943755088098,208579478719963542),(4863538454519552,5305678314021330),(16488161809813373,16658142859399078),(-6996342021120067,-6861796982252374),(7649147231356719,7819128280942424),(-9149062643003164,-8879972565267777),(2719696793371278,2889677842956982),(-1883630544147711,-1614540466412324)]⟩
theorem splitn10 : WormCoverage.split cn10.box 6 (-9014517604135471) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 6 (-9014517604135471) splitn10 arean100 arean101
def cn110 : Cut := ⟨23456,[(62489100142917890,63078619955586927),(208579478719963542,208690013684838987),(4863538454519552,5305678314021330),(16488161809813373,16658142859399078),(-6996342021120067,-6861796982252374),(7649147231356719,7819128280942424),(-9149062643003164,-9014517604135471),(2719696793371278,2889677842956982),(-1883630544147711,-1614540466412324)]⟩
def fn110 : AnnotatedLeaf := [⟨⟨53200198008299826,[0, 9, 7, 2, 8, 10, 3, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10290391142975814,[0, 9, 7, 2, 8, 3, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨4271627581375296,[0, 2, 8, 10, 3, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨3907495146953224,[0, 2, 8, 10, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨387882158323776,[0, 9, 7, 2, 8, 10, 1, 3, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩]
def tn110 : CornerProof.Search := .done
theorem checkn110 : CornerKernel.rawCheck fn110 tn110 cn110.box = true := by decide +kernel
theorem arean110 : StrictCut cn110 := physical cn110 fn110 tn110 checkn110
def cn111 : Cut := ⟨23456,[(62489100142917890,63078619955586927),(208579478719963542,208690013684838987),(4863538454519552,5305678314021330),(16488161809813373,16658142859399078),(-6996342021120067,-6861796982252374),(7649147231356719,7819128280942424),(-9014517604135471,-8879972565267777),(2719696793371278,2889677842956982),(-1883630544147711,-1614540466412324)]⟩
def fn111 : AnnotatedLeaf := [⟨⟨38480978626580651,[0, 9, 7, 2, 8, 10, 3, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15052847501520196,[0, 9, 7, 2, 8, 10, 1, 3, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10110384197456268,[0, 9, 2, 8, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5141568866821888,[0, 7, 2, 8, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2184764415281394,[0, 7, 2, 8, 1, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨1087050430267539,[0, 9, 2, 8, 10, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def tn111 : CornerProof.Search := .done
theorem checkn111 : CornerKernel.rawCheck fn111 tn111 cn111.box = true := by decide +kernel
theorem arean111 : StrictCut cn111 := physical cn111 fn111 tn111 checkn111
def cn11 : Cut := ⟨23456,[(62489100142917890,63078619955586927),(208579478719963542,208690013684838987),(4863538454519552,5305678314021330),(16488161809813373,16658142859399078),(-6996342021120067,-6861796982252374),(7649147231356719,7819128280942424),(-9149062643003164,-8879972565267777),(2719696793371278,2889677842956982),(-1883630544147711,-1614540466412324)]⟩
theorem splitn11 : WormCoverage.split cn11.box 6 (-9014517604135471) = some (cn110.box,cn111.box) := by decide +kernel
theorem arean11 : StrictCut cn11 :=
  CloudFourSplit.join cn11 cn110 cn111 6 (-9014517604135471) splitn11 arean110 arean111
def cn1 : Cut := ⟨23456,[(62489100142917890,63078619955586927),(208468943755088098,208690013684838987),(4863538454519552,5305678314021330),(16488161809813373,16658142859399078),(-6996342021120067,-6861796982252374),(7649147231356719,7819128280942424),(-9149062643003164,-8879972565267777),(2719696793371278,2889677842956982),(-1883630544147711,-1614540466412324)]⟩
theorem splitn1 : WormCoverage.split cn1.box 1 (208579478719963542) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 1 (208579478719963542) splitn1 arean10 arean11
def cn : Cut := ⟨23456,[(62489100142917890,63078619955586927),(208247873825337209,208690013684838987),(4863538454519552,5305678314021330),(16488161809813373,16658142859399078),(-6996342021120067,-6861796982252374),(7649147231356719,7819128280942424),(-9149062643003164,-8879972565267777),(2719696793371278,2889677842956982),(-1883630544147711,-1614540466412324)]⟩
theorem splitn : WormCoverage.split cn.box 1 (208468943755088098) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 1 (208468943755088098) splitn arean0 arean1
end FifthStrict.CloudFourTree23456
