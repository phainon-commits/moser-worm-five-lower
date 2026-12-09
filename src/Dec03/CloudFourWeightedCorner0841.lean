import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0841
def c18230 : Cut := ⟨18230,[(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f18230 : AnnotatedLeaf := [⟨⟨26545805892849580,[0, 9, 8, 1, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17146084198229517,[0, 7, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15082339354651986,[0, 9, 2, 10, 3, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13283364592196851,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def t18230 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) (.branch (1,3) .done (.branch (0,0) (.branch (1,0) .done .done) .done)) .done))
def c18713 : Cut := ⟨18713,[(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,0),(-3229080932824647,0)]⟩
def f18713 : AnnotatedLeaf := [⟨⟨20850045699435483,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29951947800062326,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10185795024218740,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨11069805514211384,[0, 9, 6, 2, 1, 11, 3, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t18713 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (1,3) (.branch (0,0) (.branch (1,0) .done .done) .done) .done)) .done)
def c18753 : Cut := ⟨18753,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f18753 : AnnotatedLeaf := [⟨⟨9121692502656578,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25598812139205586,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10603495386861257,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26733594009204513,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t18753 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (1,0) .done (.branch (0,0) (.branch (1,1) .done .done) .done)) .done))
def c18859 : Cut := ⟨18859,[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f18859 : AnnotatedLeaf := [⟨⟨10245863881687556,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26033017555959849,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22541700018717675,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨13237012581562854,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t18859 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (0,3) (.branch (1,0) .done .done) .done) (.branch (1,1) .done .done)))
def c18972 : Cut := ⟨18972,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]⟩
def f18972 : AnnotatedLeaf := [⟨⟨23293031531868329,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨22191699301424966,[0, 5, 10, 3, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7740614893932251,[0, 9, 5, 10, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18832248310702388,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t18972 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (1,1) (.branch (0,0) (.branch (2,3) .done .done) .done) .done) .done))
def c19015 : Cut := ⟨19015,[(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-15742490303604512,-8610882487532389),(0,10878787173485113),(-4305441243766195,-3229080932824647)]⟩
def f19015 : AnnotatedLeaf := [⟨⟨21836959189515495,[2, 10, 3, 1, 7, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14930618472443088,[0, 9, 8, 5, 3, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨23905669375719246,[5, 10, 3, 1, 7, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11384347000250105,[0, 9, 5, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩]
def t19015 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (2,3) (.branch (0,1) .done (.branch (2,0) .done .done)) .done)))
def c19292 : Cut := ⟨19292,[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-679924198342820),(-4305441243766195,-3767261088295421),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f19292 : AnnotatedLeaf := [⟨⟨23128392179282650,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14870537715225392,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨7583537913783259,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26475126229636633,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t19292 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (0,0) (.branch (1,0) .done .done) (.branch (2,1) .done .done))) .done)
def c19733 : Cut := ⟨19733,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-12918559768513574,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f19733 : AnnotatedLeaf := [⟨⟨7186513548187716,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨24174689509705512,[0, 9, 6, 2, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5912879719623018,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34783511260411687,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19733 : CornerProof.Search := (.branch (0,0) (.branch (0,3) (.branch (1,3) (.branch (1,0) .done (.branch (2,3) .done .done)) .done) .done) .done)
def cuts : List Cut := [c18230,c18713,c18753,c18859,c18972,c19015,c19292,c19733]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18230,t18230,c18230.box),(f18713,t18713,c18713.box),(f18753,t18753,c18753.box),(f18859,t18859,c18859.box),(f18972,t18972,c18972.box),(f19015,t19015,c19015.box),(f19292,t19292,c19292.box),(f19733,t19733,c19733.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18230 : FifthStrict.CornerKernel.rawCheck f18230 t18230 c18230.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18230 : StrictCut c18230 := physical c18230 f18230 t18230 check18230
theorem check18713 : FifthStrict.CornerKernel.rawCheck f18713 t18713 c18713.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18713 : StrictCut c18713 := physical c18713 f18713 t18713 check18713
theorem check18753 : FifthStrict.CornerKernel.rawCheck f18753 t18753 c18753.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18753 : StrictCut c18753 := physical c18753 f18753 t18753 check18753
theorem check18859 : FifthStrict.CornerKernel.rawCheck f18859 t18859 c18859.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18859 : StrictCut c18859 := physical c18859 f18859 t18859 check18859
theorem check18972 : FifthStrict.CornerKernel.rawCheck f18972 t18972 c18972.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18972 : StrictCut c18972 := physical c18972 f18972 t18972 check18972
theorem check19015 : FifthStrict.CornerKernel.rawCheck f19015 t19015 c19015.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19015 : StrictCut c19015 := physical c19015 f19015 t19015 check19015
theorem check19292 : FifthStrict.CornerKernel.rawCheck f19292 t19292 c19292.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19292 : StrictCut c19292 := physical c19292 f19292 t19292 check19292
theorem check19733 : FifthStrict.CornerKernel.rawCheck f19733 t19733 c19733.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19733 : StrictCut c19733 := physical c19733 f19733 t19733 check19733
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18230
  · exact area18713
  · exact area18753
  · exact area18859
  · exact area18972
  · exact area19015
  · exact area19292
  · exact area19733
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0841
