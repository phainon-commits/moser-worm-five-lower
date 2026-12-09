import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0012
def c13008 : Cut := ⟨13008,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f13008 : AnnotatedLeaf := [⟨⟨3590177965680143,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨68467416072247792,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t13008 : CornerProof.Search := (.branch (2,1) .done .done)
def c13167 : Cut := ⟨13167,[(0,4716158501352293),(120262041784483484,122030601222490594),(0,3537118876014220),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f13167 : AnnotatedLeaf := [⟨⟨18455665308254605,[4, 7, 12, 0, 2, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨53601928729673330,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t13167 : CornerProof.Search := (.branch (0,3) .done .done)
def c13202 : Cut := ⟨13202,[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]⟩
def f13202 : AnnotatedLeaf := [⟨⟨43407186746348464,[4, 7, 0, 2, 1, 11, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨28650407291579471,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t13202 : CornerProof.Search := (.branch (1,1) .done .done)
def c13265 : Cut := ⟨13265,[(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(2134640650963040,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]⟩
def f13265 : AnnotatedLeaf := [⟨⟨38348181019191675,[4, 0, 9, 8, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨33709413018736260,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t13265 : CornerProof.Search := (.branch (2,0) .done .done)
def c13318 : Cut := ⟨13318,[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f13318 : AnnotatedLeaf := [⟨⟨9169775814582147,[0, 7, 8, 10, 1, 3, 6]⟩,.terminal⟩,⟨⟨62887818223345788,[0, 7, 8, 10, 11, 6]⟩,.terminal⟩]
def t13318 : CornerProof.Search := (.branch (2,0) .done .done)
def c13432 : Cut := ⟨13432,[(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f13432 : AnnotatedLeaf := [⟨⟨63664423122430011,[0, 9, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8393170915497924,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩]
def t13432 : CornerProof.Search := (.branch (2,1) .done .done)
def c13473 : Cut := ⟨13473,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f13473 : AnnotatedLeaf := [⟨⟨1946207880826037,[4, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨70111386157101898,[4, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t13473 : CornerProof.Search := (.branch (0,0) .done .done)
def c15281 : Cut := ⟨15281,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f15281 : AnnotatedLeaf := [⟨⟨36688771153663063,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35368822884264872,[0, 9, 2, 7, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t15281 : CornerProof.Search := (.branch (1,1) .done .done)
def cuts : List Cut := [c13008,c13167,c13202,c13265,c13318,c13432,c13473,c15281]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f13008,t13008,c13008.box),(f13167,t13167,c13167.box),(f13202,t13202,c13202.box),(f13265,t13265,c13265.box),(f13318,t13318,c13318.box),(f13432,t13432,c13432.box),(f13473,t13473,c13473.box),(f15281,t15281,c15281.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check13008 : FifthStrict.CornerKernel.rawCheck f13008 t13008 c13008.box = true := check_of_batch batchCheckOK 0 rfl
theorem area13008 : StrictCut c13008 := physical c13008 f13008 t13008 check13008
theorem check13167 : FifthStrict.CornerKernel.rawCheck f13167 t13167 c13167.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13167 : StrictCut c13167 := physical c13167 f13167 t13167 check13167
theorem check13202 : FifthStrict.CornerKernel.rawCheck f13202 t13202 c13202.box = true := check_of_batch batchCheckOK 2 rfl
theorem area13202 : StrictCut c13202 := physical c13202 f13202 t13202 check13202
theorem check13265 : FifthStrict.CornerKernel.rawCheck f13265 t13265 c13265.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13265 : StrictCut c13265 := physical c13265 f13265 t13265 check13265
theorem check13318 : FifthStrict.CornerKernel.rawCheck f13318 t13318 c13318.box = true := check_of_batch batchCheckOK 4 rfl
theorem area13318 : StrictCut c13318 := physical c13318 f13318 t13318 check13318
theorem check13432 : FifthStrict.CornerKernel.rawCheck f13432 t13432 c13432.box = true := check_of_batch batchCheckOK 5 rfl
theorem area13432 : StrictCut c13432 := physical c13432 f13432 t13432 check13432
theorem check13473 : FifthStrict.CornerKernel.rawCheck f13473 t13473 c13473.box = true := check_of_batch batchCheckOK 6 rfl
theorem area13473 : StrictCut c13473 := physical c13473 f13473 t13473 check13473
theorem check15281 : FifthStrict.CornerKernel.rawCheck f15281 t15281 c15281.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15281 : StrictCut c15281 := physical c15281 f15281 t15281 check15281
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area13008
  · exact area13167
  · exact area13202
  · exact area13265
  · exact area13318
  · exact area13432
  · exact area13473
  · exact area15281
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0012
