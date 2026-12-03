import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37058
def cn0 : Cut := ⟨37058,[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-12916323731298583,-11839963420357035),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[6, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn100 : Cut := ⟨37058,[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,4421398595017775),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨24751741332438272,[3, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14760276874007296,[12, 0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13490385430703360,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6286792501557760,[2, 7, 1, 3, 4, 12, 0]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5386980592361728,[5, 12, 0, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4413023078023936,[1, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨2968394228835584,[1, 4, 12, 0, 6, 2, 7]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩]
def tn100 : CornerProof.Search := .done
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn101 : Cut := ⟨37058,[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨41110111757898154,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨13956386126612848,[0, 7, 1, 11, 5, 4, 12]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11916260066493704,[0, 9, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4028768880102985,[0, 9, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1046067206820245,[0, 9, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn101 : CornerProof.Search := .done
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨37058,[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
theorem splitn10 : WormCoverage.split cn10.box 2 (4421398595017775) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 2 (4421398595017775) splitn10 arean100 arean101
def cn11 : Cut := ⟨37058,[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨24751741332438272,[3, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14760276874007296,[12, 0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13490385430703360,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6286792501557760,[2, 7, 1, 3, 4, 12, 0]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5386980592361728,[5, 12, 0, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4413023078023936,[1, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨2968394228835584,[1, 4, 12, 0, 6, 2, 7]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨37058,[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
theorem splitn1 : WormCoverage.split cn1.box 4 (-5919981710178518) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 4 (-5919981710178518) splitn1 arean10 arean11
def cn : Cut := ⟨37058,[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 6 (-11839963420357035) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (-11839963420357035) splitn arean0 arean1
end FifthStrict.CloudFourTree37058
