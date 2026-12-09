import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0283
def c20955 : Cut := ⟨20955,[(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]⟩
def f20955 : AnnotatedLeaf := [⟨⟨5531244176883604,[2, 12, 1, 9, 8, 4, 0, 5]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23654666042317755,[2, 1, 8, 10, 5]⟩,.terminal⟩,⟨⟨42871683818726575,[6, 7, 1, 8, 4, 0]⟩,(.rotate 5 .terminal)⟩]
def t20955 : CornerProof.Search := (.branch (1,3) (.branch (0,0) .done .done) .done)
def c20959 : Cut := ⟨20959,[(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,0),(-6458161865649292,-4305441243766195),(-16318180760227671,0),(-8610882487532389,-862117231196100),(-1359848396685640,0),(2152720621883097,4305441243766194)]⟩
def f20959 : AnnotatedLeaf := [⟨⟨36070519698935695,[10, 0, 2, 1, 9, 8]⟩,(.rotate 2 .terminal)⟩,⟨⟨31471417751272599,[2, 7, 12, 1, 9, 10, 0, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4515656587719641,[2, 1, 9, 4, 11, 0, 6]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩]
def t20959 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done .done) .done)
def c20993 : Cut := ⟨20993,[(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f20993 : AnnotatedLeaf := [⟨⟨25182472609408948,[0, 5, 10, 1, 4, 7, 12]⟩,(.cut 3 5 true (.side 4 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16673414699502498,[4, 12, 0, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨30201706729016489,[4, 12, 0, 10, 1, 6]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩]
def t20993 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done .done))
def c21258 : Cut := ⟨21258,[(4716158501352293,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(6458161865649291,7534522176590839),(-11218749272656524,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]⟩
def f21258 : AnnotatedLeaf := [⟨⟨27470463036286896,[4, 7, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9910802060437360,[7, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨34676328941203678,[4, 7, 12, 0, 9, 8, 5, 1, 11]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩]
def t21258 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) .done .done))
def c21735 : Cut := ⟨21735,[(63668139768255964,64257659580925000),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f21735 : AnnotatedLeaf := [⟨⟨32046834780797800,[2, 10, 1, 5, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨24932906871883635,[0, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15077852385246499,[0, 9, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t21735 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done .done))
def c21798 : Cut := ⟨21798,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]⟩
def f21798 : AnnotatedLeaf := [⟨⟨25822778454517730,[9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25887945252895405,[9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20346870330514800,[4, 0, 9, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t21798 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) .done .done))
def c24262 : Cut := ⟨24262,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-7534522176590841,-7265432098855454),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f24262 : AnnotatedLeaf := [⟨⟨11716832484528933,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨18457230975657861,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨41883530577741141,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t24262 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c25988 : Cut := ⟨25988,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f25988 : AnnotatedLeaf := [⟨⟨11834653424194785,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨49321586298832051,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10901354314901099,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t25988 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done .done) .done)
def cuts : List Cut := [c20955,c20959,c20993,c21258,c21735,c21798,c24262,c25988]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20955,t20955,c20955.box),(f20959,t20959,c20959.box),(f20993,t20993,c20993.box),(f21258,t21258,c21258.box),(f21735,t21735,c21735.box),(f21798,t21798,c21798.box),(f24262,t24262,c24262.box),(f25988,t25988,c25988.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20955 : FifthStrict.CornerKernel.rawCheck f20955 t20955 c20955.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20955 : StrictCut c20955 := physical c20955 f20955 t20955 check20955
theorem check20959 : FifthStrict.CornerKernel.rawCheck f20959 t20959 c20959.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20959 : StrictCut c20959 := physical c20959 f20959 t20959 check20959
theorem check20993 : FifthStrict.CornerKernel.rawCheck f20993 t20993 c20993.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20993 : StrictCut c20993 := physical c20993 f20993 t20993 check20993
theorem check21258 : FifthStrict.CornerKernel.rawCheck f21258 t21258 c21258.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21258 : StrictCut c21258 := physical c21258 f21258 t21258 check21258
theorem check21735 : FifthStrict.CornerKernel.rawCheck f21735 t21735 c21735.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21735 : StrictCut c21735 := physical c21735 f21735 t21735 check21735
theorem check21798 : FifthStrict.CornerKernel.rawCheck f21798 t21798 c21798.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21798 : StrictCut c21798 := physical c21798 f21798 t21798 check21798
theorem check24262 : FifthStrict.CornerKernel.rawCheck f24262 t24262 c24262.box = true := check_of_batch batchCheckOK 6 rfl
theorem area24262 : StrictCut c24262 := physical c24262 f24262 t24262 check24262
theorem check25988 : FifthStrict.CornerKernel.rawCheck f25988 t25988 c25988.box = true := check_of_batch batchCheckOK 7 rfl
theorem area25988 : StrictCut c25988 := physical c25988 f25988 t25988 check25988
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20955
  · exact area20959
  · exact area20993
  · exact area21258
  · exact area21735
  · exact area21798
  · exact area24262
  · exact area25988
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0283
