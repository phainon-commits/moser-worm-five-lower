import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0947
def c2898 : Cut := ⟨2898,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(-9687242798473938,-8610882487532389),(5099431487571146,5439393586742556),(-11839963420357035,-9687242798473938),(1359848396685639,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f2898 : AnnotatedLeaf := [⟨⟨5317982737741735,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11971029770786155,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22812953432082969,[0, 9, 6, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25838740436576230,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6116887660740845,[0, 6, 2, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t2898 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (2,0) .done (.branch (2,1) .done (.branch (1,0) .done (.branch (1,1) .done .done)))) .done))
def c3393 : Cut := ⟨3393,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f3393 : AnnotatedLeaf := [⟨⟨297439336669758,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23494668279652030,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨16181990682516887,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨18811743385570173,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13271752353519086,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t3393 : CornerProof.Search := (.branch (2,0) (.branch (0,1) (.branch (0,3) (.branch (2,3) .done (.branch (0,0) .done (.branch (2,1) .done .done))) .done) .done) .done)
def c3866 : Cut := ⟨3866,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f3866 : AnnotatedLeaf := [⟨⟨19032544373923963,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3904811473171261,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11880300552803826,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21288473594406672,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15951464043622212,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3866 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done (.branch (0,1) .done (.branch (0,0) (.branch (1,3) (.branch (0,3) .done .done) .done) .done))) .done)
def c4170 : Cut := ⟨4170,[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f4170 : AnnotatedLeaf := [⟨⟨12421739573142259,[6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨4432596596221313,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨828405157883049,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27539226301240598,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26835626409440714,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t4170 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (1,0) .done (.branch (2,1) .done (.branch (0,0) .done (.branch (1,1) .done .done))))) .done)
def c4852 : Cut := ⟨4852,[(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f4852 : AnnotatedLeaf := [⟨⟨4485222779163003,[0, 8, 10, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12054920590859397,[0, 2, 10, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7864298295333841,[0, 8, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12139902579079156,[0, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨35513249793492536,[0, 9, 8, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t4852 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) (.branch (2,1) (.branch (1,0) .done (.branch (2,3) .done (.branch (1,1) .done .done))) .done) .done))
def c5034 : Cut := ⟨5034,[(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(0,14148475504056880),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f5034 : AnnotatedLeaf := [⟨⟨3761653353916259,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨521776532940192,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11799644902449448,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨51120997563456297,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4853521685165737,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t5034 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) (.branch (1,1) (.branch (2,0) (.branch (2,2) (.branch (0,3) .done .done) .done) .done) .done) .done))
def c5441 : Cut := ⟨5441,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f5441 : AnnotatedLeaf := [⟨⟨15812562855041882,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7156764058899486,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2358992474403287,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28429751950655776,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18299522698927502,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t5441 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (0,0) .done .done) (.branch (0,0) .done (.branch (1,0) (.branch (0,1) .done .done) .done))) .done)
def c5556 : Cut := ⟨5556,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f5556 : AnnotatedLeaf := [⟨⟨4143317705875437,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1377000084273501,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22739970595797623,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨31164213746226776,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨12633091905754595,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t5556 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done))))
def cuts : List Cut := [c2898,c3393,c3866,c4170,c4852,c5034,c5441,c5556]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2898,t2898,c2898.box),(f3393,t3393,c3393.box),(f3866,t3866,c3866.box),(f4170,t4170,c4170.box),(f4852,t4852,c4852.box),(f5034,t5034,c5034.box),(f5441,t5441,c5441.box),(f5556,t5556,c5556.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2898 : FifthStrict.CornerKernel.rawCheck f2898 t2898 c2898.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2898 : StrictCut c2898 := physical c2898 f2898 t2898 check2898
theorem check3393 : FifthStrict.CornerKernel.rawCheck f3393 t3393 c3393.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3393 : StrictCut c3393 := physical c3393 f3393 t3393 check3393
theorem check3866 : FifthStrict.CornerKernel.rawCheck f3866 t3866 c3866.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3866 : StrictCut c3866 := physical c3866 f3866 t3866 check3866
theorem check4170 : FifthStrict.CornerKernel.rawCheck f4170 t4170 c4170.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4170 : StrictCut c4170 := physical c4170 f4170 t4170 check4170
theorem check4852 : FifthStrict.CornerKernel.rawCheck f4852 t4852 c4852.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4852 : StrictCut c4852 := physical c4852 f4852 t4852 check4852
theorem check5034 : FifthStrict.CornerKernel.rawCheck f5034 t5034 c5034.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5034 : StrictCut c5034 := physical c5034 f5034 t5034 check5034
theorem check5441 : FifthStrict.CornerKernel.rawCheck f5441 t5441 c5441.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5441 : StrictCut c5441 := physical c5441 f5441 t5441 check5441
theorem check5556 : FifthStrict.CornerKernel.rawCheck f5556 t5556 c5556.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5556 : StrictCut c5556 := physical c5556 f5556 t5556 check5556
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2898
  · exact area3393
  · exact area3866
  · exact area4170
  · exact area4852
  · exact area5034
  · exact area5441
  · exact area5556
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0947
