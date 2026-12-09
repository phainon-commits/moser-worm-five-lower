import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0482
def c10710 : Cut := ⟨10710,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f10710 : AnnotatedLeaf := [⟨⟨38429105477919646,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13066846411684632,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20561642148323656,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t10710 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (0,0) .done .done)))
def c10775 : Cut := ⟨10775,[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f10775 : AnnotatedLeaf := [⟨⟨26770296760900514,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4467487820003200,[2, 7, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨40819809457024221,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t10775 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done (.branch (1,0) .done .done)))
def c10799 : Cut := ⟨10799,[(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,0),(-1614540466412324,-538180155470775)]⟩
def f10799 : AnnotatedLeaf := [⟨⟨16283516750323301,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37249965028710041,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18524112258894593,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t10799 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c10847 : Cut := ⟨10847,[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(205152894808824767,212227132560853208),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f10847 : AnnotatedLeaf := [⟨⟨21261962503407734,[0, 6, 7, 8, 3, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13641456954212790,[0, 7, 8, 3, 4, 10]⟩,.terminal⟩,⟨⟨37154174580307411,[0, 2, 9, 1, 5, 10]⟩,.terminal⟩]
def t10847 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (2,0) .done .done)) .done)
def c11081 : Cut := ⟨11081,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f11081 : AnnotatedLeaf := [⟨⟨21793857002892986,[4, 0, 5, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨33573989633826041,[4, 9, 5, 6, 10, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16689747401208908,[4, 0, 2, 1, 11, 7]⟩,(.rotate 2 .terminal)⟩]
def t11081 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) (.branch (1,1) .done .done) .done))
def c11091 : Cut := ⟨11091,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f11091 : AnnotatedLeaf := [⟨⟨3112249563209966,[9, 5, 10, 1, 7, 4]⟩,.terminal⟩,⟨⟨39635557350165240,[0, 5, 6, 10, 1, 7, 4]⟩,.terminal⟩,⟨⟨29309787124552728,[4, 0, 2, 1, 11, 7]⟩,(.rotate 2 .terminal)⟩]
def t11091 : CornerProof.Search := (.branch (1,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)
def c11350 : Cut := ⟨11350,[(62489100142917890,63668139768255964),(313035020527258482,314803579965265592),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f11350 : AnnotatedLeaf := [⟨⟨28822580193564221,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17061527404726092,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨26173486439637621,[0, 9, 6, 7, 10, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩]
def t11350 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done .done) .done))
def c11365 : Cut := ⟨11365,[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f11365 : AnnotatedLeaf := [⟨⟨7451996624299837,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨41938680391860141,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22666917021767957,[2, 7, 1, 5, 12, 0, 9]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩]
def t11365 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) (.branch (2,1) .done .done) .done))
def cuts : List Cut := [c10710,c10775,c10799,c10847,c11081,c11091,c11350,c11365]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10710,t10710,c10710.box),(f10775,t10775,c10775.box),(f10799,t10799,c10799.box),(f10847,t10847,c10847.box),(f11081,t11081,c11081.box),(f11091,t11091,c11091.box),(f11350,t11350,c11350.box),(f11365,t11365,c11365.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10710 : FifthStrict.CornerKernel.rawCheck f10710 t10710 c10710.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10710 : StrictCut c10710 := physical c10710 f10710 t10710 check10710
theorem check10775 : FifthStrict.CornerKernel.rawCheck f10775 t10775 c10775.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10775 : StrictCut c10775 := physical c10775 f10775 t10775 check10775
theorem check10799 : FifthStrict.CornerKernel.rawCheck f10799 t10799 c10799.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10799 : StrictCut c10799 := physical c10799 f10799 t10799 check10799
theorem check10847 : FifthStrict.CornerKernel.rawCheck f10847 t10847 c10847.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10847 : StrictCut c10847 := physical c10847 f10847 t10847 check10847
theorem check11081 : FifthStrict.CornerKernel.rawCheck f11081 t11081 c11081.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11081 : StrictCut c11081 := physical c11081 f11081 t11081 check11081
theorem check11091 : FifthStrict.CornerKernel.rawCheck f11091 t11091 c11091.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11091 : StrictCut c11091 := physical c11091 f11091 t11091 check11091
theorem check11350 : FifthStrict.CornerKernel.rawCheck f11350 t11350 c11350.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11350 : StrictCut c11350 := physical c11350 f11350 t11350 check11350
theorem check11365 : FifthStrict.CornerKernel.rawCheck f11365 t11365 c11365.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11365 : StrictCut c11365 := physical c11365 f11365 t11365 check11365
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10710
  · exact area10775
  · exact area10799
  · exact area10847
  · exact area11081
  · exact area11091
  · exact area11350
  · exact area11365
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0482
