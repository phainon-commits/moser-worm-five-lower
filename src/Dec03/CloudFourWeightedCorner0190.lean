import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0190
def c6101 : Cut := ⟨6101,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6101 : AnnotatedLeaf := [⟨⟨8760770641812186,[2, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4764124723305752,[2, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11006051116734447,[2, 7, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12086454507219870,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29886237110964853,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5553955937890825,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t6101 : CornerProof.Search := (.branch (2,0) .done .done)
def c6133 : Cut := ⟨6133,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f6133 : AnnotatedLeaf := [⟨⟨15118908208255925,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6033610843426400,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21030342230456881,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16817043770375559,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩,⟨⟨9351149030173659,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3706539955239508,[0, 6, 2, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t6133 : CornerProof.Search := (.branch (1,3) .done .done)
def c6160 : Cut := ⟨6160,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6160 : AnnotatedLeaf := [⟨⟨10510878258545712,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14926646600728770,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9050852402778367,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨390757668334523,[0, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6522654715872584,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30655804391667978,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t6160 : CornerProof.Search := (.branch (1,1) .done .done)
def c6175 : Cut := ⟨6175,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6175 : AnnotatedLeaf := [⟨⟨4953724250005417,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10942011803530683,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨3957592143689757,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5955618297713132,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15716568809128465,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨30532078733860478,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t6175 : CornerProof.Search := (.branch (1,3) .done .done)
def c6274 : Cut := ⟨6274,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6274 : AnnotatedLeaf := [⟨⟨1484047695915790,[2, 1, 11, 12, 0, 7]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15828774748665280,[2, 10, 1, 11, 6, 4, 0, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4509641228794653,[8, 5, 1, 11, 6, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16662949198649151,[9, 2, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15081203078450466,[8, 5, 10, 1, 4, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18490978087452592,[8, 5, 10, 1, 6, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t6274 : CornerProof.Search := (.branch (1,3) .done .done)
def c6326 : Cut := ⟨6326,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f6326 : AnnotatedLeaf := [⟨⟨14201016972323605,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6586787920185512,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9662464579447361,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15729088975936832,[0, 9, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4422294598481599,[0, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21455940991553024,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t6326 : CornerProof.Search := (.branch (1,1) .done .done)
def c6371 : Cut := ⟨6371,[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f6371 : AnnotatedLeaf := [⟨⟨15606151426962041,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2697401309084814,[0, 9, 6, 2, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1735243853954879,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨16942531421874264,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20906522928432936,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14169743097618999,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t6371 : CornerProof.Search := (.branch (2,3) .done .done)
def c6425 : Cut := ⟨6425,[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6425 : AnnotatedLeaf := [⟨⟨4246074433190226,[2, 1, 11, 8, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3153261067686809,[2, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨1946812588155204,[9, 6, 1, 4, 0]⟩,.terminal⟩,⟨⟨17820537136382945,[2, 6, 1, 4, 12, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨27032624954011382,[8, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17858283858501368,[8, 9, 6, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t6425 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c6101,c6133,c6160,c6175,c6274,c6326,c6371,c6425]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6101,t6101,c6101.box),(f6133,t6133,c6133.box),(f6160,t6160,c6160.box),(f6175,t6175,c6175.box),(f6274,t6274,c6274.box),(f6326,t6326,c6326.box),(f6371,t6371,c6371.box),(f6425,t6425,c6425.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6101 : FifthStrict.CornerKernel.rawCheck f6101 t6101 c6101.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6101 : StrictCut c6101 := physical c6101 f6101 t6101 check6101
theorem check6133 : FifthStrict.CornerKernel.rawCheck f6133 t6133 c6133.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6133 : StrictCut c6133 := physical c6133 f6133 t6133 check6133
theorem check6160 : FifthStrict.CornerKernel.rawCheck f6160 t6160 c6160.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6160 : StrictCut c6160 := physical c6160 f6160 t6160 check6160
theorem check6175 : FifthStrict.CornerKernel.rawCheck f6175 t6175 c6175.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6175 : StrictCut c6175 := physical c6175 f6175 t6175 check6175
theorem check6274 : FifthStrict.CornerKernel.rawCheck f6274 t6274 c6274.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6274 : StrictCut c6274 := physical c6274 f6274 t6274 check6274
theorem check6326 : FifthStrict.CornerKernel.rawCheck f6326 t6326 c6326.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6326 : StrictCut c6326 := physical c6326 f6326 t6326 check6326
theorem check6371 : FifthStrict.CornerKernel.rawCheck f6371 t6371 c6371.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6371 : StrictCut c6371 := physical c6371 f6371 t6371 check6371
theorem check6425 : FifthStrict.CornerKernel.rawCheck f6425 t6425 c6425.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6425 : StrictCut c6425 := physical c6425 f6425 t6425 check6425
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6101
  · exact area6133
  · exact area6160
  · exact area6175
  · exact area6274
  · exact area6326
  · exact area6371
  · exact area6425
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0190
