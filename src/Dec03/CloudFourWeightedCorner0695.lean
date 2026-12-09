import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0695
def c3621 : Cut := ⟨3621,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8072702332061615,-7534522176590841),(-16318180760227671,-14958332363542032),(-8610882487532389,-8341792409797002),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f3621 : AnnotatedLeaf := [⟨⟨41646438755502206,[2, 7, 1, 8, 4, 0, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨20021364777140050,[9, 6, 2, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨3868874761852666,[12, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨6520915743433012,[9, 6, 2, 7, 1, 12]⟩,.terminal⟩]
def t3621 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (2,1) .done .done))))
def c3763 : Cut := ⟨3763,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f3763 : AnnotatedLeaf := [⟨⟨7793665712275607,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16705295340332065,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6291998422892116,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨41266634562428146,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t3763 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) (.branch (1,1) .done .done) .done)))
def c3859 : Cut := ⟨3859,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3859 : AnnotatedLeaf := [⟨⟨3337272816199209,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14076955398467487,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27402061068109701,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27241304755151538,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t3859 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (0,3) .done (.branch (1,3) .done .done))) .done)
def c4098 : Cut := ⟨4098,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4098 : AnnotatedLeaf := [⟨⟨27398791931784596,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4118472175418411,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨19398663782652696,[2, 7, 10, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21141666148072231,[4, 0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4098 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (0,3) (.branch (1,0) .done .done) .done) .done))
def c4232 : Cut := ⟨4232,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f4232 : AnnotatedLeaf := [⟨⟨19225244106742215,[6, 2, 7, 10, 1, 11, 5, 0]⟩,.terminal⟩,⟨⟨42447485128528421,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨2383273724249521,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8001591078407777,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4232 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (1,3) .done (.branch (2,3) .done .done)) .done))
def c4738 : Cut := ⟨4738,[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f4738 : AnnotatedLeaf := [⟨⟨2889123364274460,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨17303992057349277,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨29153219706398985,[0, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22711258909905211,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t4738 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (1,3) (.branch (1,0) .done .done) .done)) .done)
def c4823 : Cut := ⟨4823,[(61310060517579817,63668139768255964),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8191999443598927,-7534522176590841),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f4823 : AnnotatedLeaf := [⟨⟨27798799516358614,[0, 9, 8, 3, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨34374043226931710,[0, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3857298637312879,[0, 9, 8, 10, 3, 1, 11, 6, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨6027452657324730,[0, 9, 2, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t4823 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) (.branch (0,0) (.branch (2,0) .done .done) .done) .done))
def c4855 : Cut := ⟨4855,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(0,14148475504056880),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f4855 : AnnotatedLeaf := [⟨⟨1914104851673749,[0, 6, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨26504592282716406,[0, 6, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨4465926975992817,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨39172969927544961,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩]
def t4855 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) (.branch (0,0) .done .done) (.branch (0,0) .done .done)))
def cuts : List Cut := [c3621,c3763,c3859,c4098,c4232,c4738,c4823,c4855]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3621,t3621,c3621.box),(f3763,t3763,c3763.box),(f3859,t3859,c3859.box),(f4098,t4098,c4098.box),(f4232,t4232,c4232.box),(f4738,t4738,c4738.box),(f4823,t4823,c4823.box),(f4855,t4855,c4855.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3621 : FifthStrict.CornerKernel.rawCheck f3621 t3621 c3621.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3621 : StrictCut c3621 := physical c3621 f3621 t3621 check3621
theorem check3763 : FifthStrict.CornerKernel.rawCheck f3763 t3763 c3763.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3763 : StrictCut c3763 := physical c3763 f3763 t3763 check3763
theorem check3859 : FifthStrict.CornerKernel.rawCheck f3859 t3859 c3859.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3859 : StrictCut c3859 := physical c3859 f3859 t3859 check3859
theorem check4098 : FifthStrict.CornerKernel.rawCheck f4098 t4098 c4098.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4098 : StrictCut c4098 := physical c4098 f4098 t4098 check4098
theorem check4232 : FifthStrict.CornerKernel.rawCheck f4232 t4232 c4232.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4232 : StrictCut c4232 := physical c4232 f4232 t4232 check4232
theorem check4738 : FifthStrict.CornerKernel.rawCheck f4738 t4738 c4738.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4738 : StrictCut c4738 := physical c4738 f4738 t4738 check4738
theorem check4823 : FifthStrict.CornerKernel.rawCheck f4823 t4823 c4823.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4823 : StrictCut c4823 := physical c4823 f4823 t4823 check4823
theorem check4855 : FifthStrict.CornerKernel.rawCheck f4855 t4855 c4855.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4855 : StrictCut c4855 := physical c4855 f4855 t4855 check4855
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3621
  · exact area3763
  · exact area3859
  · exact area4098
  · exact area4232
  · exact area4738
  · exact area4823
  · exact area4855
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0695
