import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0100
def c7601 : Cut := ⟨7601,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f7601 : AnnotatedLeaf := [⟨⟨61084183793388800,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨10973410244539136,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩]
def t7601 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (0,3) .done .done)))
def c8753 : Cut := ⟨8753,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f8753 : AnnotatedLeaf := [⟨⟨47406265994190080,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨24651328043737856,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩]
def t8753 : CornerProof.Search := (.branch (2,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)
def c8935 : Cut := ⟨8935,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f8935 : AnnotatedLeaf := [⟨⟨56663564533843200,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨15394029504084736,[9, 6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩]
def t8935 : CornerProof.Search := (.branch (1,1) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)
def c8996 : Cut := ⟨8996,[(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,-312679517808780)]⟩
def f8996 : AnnotatedLeaf := [⟨⟨6880088034055424,[6, 2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨65177506003872512,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩]
def t8996 : CornerProof.Search := (.branch (1,3) (.branch (2,1) (.branch (0,3) .done .done) .done) .done)
def c9453 : Cut := ⟨9453,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f9453 : AnnotatedLeaf := [⟨⟨34234730991361280,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨37822863046566656,[6, 2, 7, 10, 1, 11, 4, 0]⟩,.terminal⟩]
def t9453 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (1,0) .done .done) .done) .done)
def c9764 : Cut := ⟨9764,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-554611448639242)]⟩
def f9764 : AnnotatedLeaf := [⟨⟨31452756030950144,[0, 6, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨40604838006977792,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩]
def t9764 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (1,0) .done .done) .done) .done)
def c10479 : Cut := ⟨10479,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f10479 : AnnotatedLeaf := [⟨⟨30880277374607104,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨41177316663320832,[12, 9, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩]
def t10479 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
def c10700 : Cut := ⟨10700,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(-2719696793371279,0),(-3655386629519955,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2360767469117223),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f10700 : AnnotatedLeaf := [⟨⟨42318732724750336,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨29738861313177600,[0, 2, 7, 10, 1, 5]⟩,.terminal⟩]
def t10700 : CornerProof.Search := (.branch (1,1) (.branch (1,0) (.branch (1,3) .done .done) .done) .done)
def cuts : List Cut := [c7601,c8753,c8935,c8996,c9453,c9764,c10479,c10700]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7601,t7601,c7601.box),(f8753,t8753,c8753.box),(f8935,t8935,c8935.box),(f8996,t8996,c8996.box),(f9453,t9453,c9453.box),(f9764,t9764,c9764.box),(f10479,t10479,c10479.box),(f10700,t10700,c10700.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7601 : FifthStrict.CornerKernel.rawCheck f7601 t7601 c7601.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7601 : StrictCut c7601 := physical c7601 f7601 t7601 check7601
theorem check8753 : FifthStrict.CornerKernel.rawCheck f8753 t8753 c8753.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8753 : StrictCut c8753 := physical c8753 f8753 t8753 check8753
theorem check8935 : FifthStrict.CornerKernel.rawCheck f8935 t8935 c8935.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8935 : StrictCut c8935 := physical c8935 f8935 t8935 check8935
theorem check8996 : FifthStrict.CornerKernel.rawCheck f8996 t8996 c8996.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8996 : StrictCut c8996 := physical c8996 f8996 t8996 check8996
theorem check9453 : FifthStrict.CornerKernel.rawCheck f9453 t9453 c9453.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9453 : StrictCut c9453 := physical c9453 f9453 t9453 check9453
theorem check9764 : FifthStrict.CornerKernel.rawCheck f9764 t9764 c9764.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9764 : StrictCut c9764 := physical c9764 f9764 t9764 check9764
theorem check10479 : FifthStrict.CornerKernel.rawCheck f10479 t10479 c10479.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10479 : StrictCut c10479 := physical c10479 f10479 t10479 check10479
theorem check10700 : FifthStrict.CornerKernel.rawCheck f10700 t10700 c10700.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10700 : StrictCut c10700 := physical c10700 f10700 t10700 check10700
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7601
  · exact area8753
  · exact area8935
  · exact area8996
  · exact area9453
  · exact area9764
  · exact area10479
  · exact area10700
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0100
