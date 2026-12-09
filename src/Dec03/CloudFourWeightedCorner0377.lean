import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0377
def c10162 : Cut := ⟨10162,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f10162 : AnnotatedLeaf := [⟨⟨20081116447325775,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2229382984410424,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8604737127682457,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8761904972457531,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32380452506051746,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t10162 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def c10166 : Cut := ⟨10166,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f10166 : AnnotatedLeaf := [⟨⟨20081116447325775,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2229382984410424,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8604737127682457,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8761904972457531,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32380452506051746,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t10166 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done .done) .done)
def c10168 : Cut := ⟨10168,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f10168 : AnnotatedLeaf := [⟨⟨20081116447325775,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2229382984410424,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8604737127682457,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8761904972457531,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32380452506051746,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t10168 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done .done) .done)
def c10227 : Cut := ⟨10227,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-11734200166131925,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f10227 : AnnotatedLeaf := [⟨⟨10918591777513072,[0, 2, 8, 11, 5]⟩,.terminal⟩,⟨⟨3730965602389955,[0, 7, 8, 11, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11371032691055902,[0, 6, 2, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38911625392911650,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7125378574057354,[0, 9, 7, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t10227 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done .done))
def c10431 : Cut := ⟨10431,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f10431 : AnnotatedLeaf := [⟨⟨954192137581580,[0, 6, 2, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨16734386593046632,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13404785745555041,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25262317467714399,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15701912094030281,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10431 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done .done))
def c10515 : Cut := ⟨10515,[(70742377520284405,73100456770960552),(344426950551884685,344869090411386463),(5305678314021330,7074237752028440),(-10878787173485114,-10198862975142295),(-8072702332061615,-7534522176590841),(-11558711371827934,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f10515 : AnnotatedLeaf := [⟨⟨8988591822232577,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6413624435868734,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨29458672063698544,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4774811585077517,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22421894131050561,[0, 9, 6, 2, 7, 1, 3, 8, 5, 4, 12]⟩,(.rotate 2 .terminal)⟩]
def t10515 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) .done .done))
def c10562 : Cut := ⟨10562,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,14148475504056880),(-14958332363542032,-14278408165199213),(6458161865649291,7534522176590839),(-16318180760227671,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,6458161865649291)]⟩
def f10562 : AnnotatedLeaf := [⟨⟨5867886225549030,[7, 0, 2, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨4193003578642724,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨1847661841314511,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨45116919428708424,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨15032122963713244,[0, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t10562 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c10658 : Cut := ⟨10658,[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f10658 : AnnotatedLeaf := [⟨⟨15593754422310973,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6434824212380257,[4, 7, 0, 2, 1, 11, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3980553656317913,[4, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27069555551819730,[9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18978906195099060,[9, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t10658 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done .done))
def cuts : List Cut := [c10162,c10166,c10168,c10227,c10431,c10515,c10562,c10658]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10162,t10162,c10162.box),(f10166,t10166,c10166.box),(f10168,t10168,c10168.box),(f10227,t10227,c10227.box),(f10431,t10431,c10431.box),(f10515,t10515,c10515.box),(f10562,t10562,c10562.box),(f10658,t10658,c10658.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10162 : FifthStrict.CornerKernel.rawCheck f10162 t10162 c10162.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10162 : StrictCut c10162 := physical c10162 f10162 t10162 check10162
theorem check10166 : FifthStrict.CornerKernel.rawCheck f10166 t10166 c10166.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10166 : StrictCut c10166 := physical c10166 f10166 t10166 check10166
theorem check10168 : FifthStrict.CornerKernel.rawCheck f10168 t10168 c10168.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10168 : StrictCut c10168 := physical c10168 f10168 t10168 check10168
theorem check10227 : FifthStrict.CornerKernel.rawCheck f10227 t10227 c10227.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10227 : StrictCut c10227 := physical c10227 f10227 t10227 check10227
theorem check10431 : FifthStrict.CornerKernel.rawCheck f10431 t10431 c10431.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10431 : StrictCut c10431 := physical c10431 f10431 t10431 check10431
theorem check10515 : FifthStrict.CornerKernel.rawCheck f10515 t10515 c10515.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10515 : StrictCut c10515 := physical c10515 f10515 t10515 check10515
theorem check10562 : FifthStrict.CornerKernel.rawCheck f10562 t10562 c10562.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10562 : StrictCut c10562 := physical c10562 f10562 t10562 check10562
theorem check10658 : FifthStrict.CornerKernel.rawCheck f10658 t10658 c10658.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10658 : StrictCut c10658 := physical c10658 f10658 t10658 check10658
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10162
  · exact area10166
  · exact area10168
  · exact area10227
  · exact area10431
  · exact area10515
  · exact area10562
  · exact area10658
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0377
