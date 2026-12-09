import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0263
def c7500 : Cut := ⟨7500,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-9160730929205724),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7500 : AnnotatedLeaf := [⟨⟨26121435060123572,[0, 2, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22320057078951796,[0, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23616101898852567,[0, 8, 10, 1, 6, 4]⟩,.terminal⟩]
def t7500 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def c7604 : Cut := ⟨7604,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-9101333854440260),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f7604 : AnnotatedLeaf := [⟨⟨1861784050729696,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43068827415234041,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨27126982571964197,[6, 2, 10, 1, 8, 5, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t7604 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) .done .done))
def c7613 : Cut := ⟨7613,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f7613 : AnnotatedLeaf := [⟨⟨11440466114445656,[0, 6, 2, 10, 1, 8, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨11228540767000512,[0, 6, 2, 7, 10, 1, 3, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨49388587156481766,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7613 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c7637 : Cut := ⟨7637,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-6458161865649292,-5381801554707744),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f7637 : AnnotatedLeaf := [⟨⟨16685254682278237,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11281183295787508,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨44091156059862189,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t7637 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done .done) .done)
def c7790 : Cut := ⟨7790,[(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,14958332363542030),(8610882487532388,10763603109415485),(0,5439393586742556),(0,4305441243766194)]⟩
def f7790 : AnnotatedLeaf := [⟨⟨25656917725713108,[0, 9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨39179262107886917,[0, 9, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7221414204327909,[5, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t7790 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c7826 : Cut := ⟨7826,[(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14278408165199210),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f7826 : AnnotatedLeaf := [⟨⟨32147329399919638,[0, 7, 8, 10, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18629466567749424,[0, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21280798070258872,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t7826 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c7989 : Cut := ⟨7989,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-137591093511661)]⟩
def f7989 : AnnotatedLeaf := [⟨⟨25046406204358250,[4, 0, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨24739562775512632,[4, 0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22271625058057053,[4, 0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩]
def t7989 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done .done) .done)
def c8157 : Cut := ⟨8157,[(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f8157 : AnnotatedLeaf := [⟨⟨3675104469552492,[0, 2, 7, 10, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11394508273930958,[0, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨56987981294444485,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t8157 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done .done))
def cuts : List Cut := [c7500,c7604,c7613,c7637,c7790,c7826,c7989,c8157]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7500,t7500,c7500.box),(f7604,t7604,c7604.box),(f7613,t7613,c7613.box),(f7637,t7637,c7637.box),(f7790,t7790,c7790.box),(f7826,t7826,c7826.box),(f7989,t7989,c7989.box),(f8157,t8157,c8157.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7500 : FifthStrict.CornerKernel.rawCheck f7500 t7500 c7500.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7500 : StrictCut c7500 := physical c7500 f7500 t7500 check7500
theorem check7604 : FifthStrict.CornerKernel.rawCheck f7604 t7604 c7604.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7604 : StrictCut c7604 := physical c7604 f7604 t7604 check7604
theorem check7613 : FifthStrict.CornerKernel.rawCheck f7613 t7613 c7613.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7613 : StrictCut c7613 := physical c7613 f7613 t7613 check7613
theorem check7637 : FifthStrict.CornerKernel.rawCheck f7637 t7637 c7637.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7637 : StrictCut c7637 := physical c7637 f7637 t7637 check7637
theorem check7790 : FifthStrict.CornerKernel.rawCheck f7790 t7790 c7790.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7790 : StrictCut c7790 := physical c7790 f7790 t7790 check7790
theorem check7826 : FifthStrict.CornerKernel.rawCheck f7826 t7826 c7826.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7826 : StrictCut c7826 := physical c7826 f7826 t7826 check7826
theorem check7989 : FifthStrict.CornerKernel.rawCheck f7989 t7989 c7989.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7989 : StrictCut c7989 := physical c7989 f7989 t7989 check7989
theorem check8157 : FifthStrict.CornerKernel.rawCheck f8157 t8157 c8157.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8157 : StrictCut c8157 := physical c8157 f8157 t8157 check8157
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7500
  · exact area7604
  · exact area7613
  · exact area7637
  · exact area7790
  · exact area7826
  · exact area7989
  · exact area8157
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0263
