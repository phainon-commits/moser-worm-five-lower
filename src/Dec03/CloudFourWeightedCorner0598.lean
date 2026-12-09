import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0598
def c31384 : Cut := ⟨31384,[(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11301783264886261,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f31384 : AnnotatedLeaf := [⟨⟨6461692759814743,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12202055640643789,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19309341064366756,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13138297654135577,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20946206918967068,[0, 9, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31384 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def c31394 : Cut := ⟨31394,[(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f31394 : AnnotatedLeaf := [⟨⟨13811505152168233,[0, 9, 6, 2, 7, 10, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1916643656881948,[0, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16529358637508573,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21360905052650684,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18439181538718495,[0, 9, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t31394 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (1,0) .done .done)))
def c31397 : Cut := ⟨31397,[(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f31397 : AnnotatedLeaf := [⟨⟨29807307600356310,[0, 2, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨5955427993607278,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4817805252963405,[0, 2, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨4618618535434588,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4, 5, 12]⟩,(.cut 2 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26858434655566352,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31397 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c31471 : Cut := ⟨31471,[(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,16318180760227669),(-12916323731298583,-4584686037941376),(2719696793371278,5439393586742556),(0,2152720621883097)]⟩
def f31471 : AnnotatedLeaf := [⟨⟨2824333352231677,[0, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1679211434806211,[0, 6, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4643464637733748,[2, 10, 1, 11, 4, 12, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨23107310193830069,[0, 2, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨39803274419326229,[0, 2, 1, 11, 4, 12]⟩,.terminal⟩]
def t31471 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)
def c31482 : Cut := ⟨31482,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-13598483966856393),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f31482 : AnnotatedLeaf := [⟨⟨8649090954713405,[4, 0, 6, 7, 1, 11]⟩,(.rotate 3 .terminal)⟩,⟨⟨24838086860349878,[6, 7, 10, 1, 8, 4, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13857597454524445,[4, 9, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13758032594538478,[6, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10954786173801727,[4, 0, 2, 10, 1, 8]⟩,(.rotate 1 .terminal)⟩]
def t31482 : CornerProof.Search := (.branch (0,0) (.branch (1,3) .done .done) (.branch (1,0) .done .done))
def c31608 : Cut := ⟨31608,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-1359848396685640),(-4305441243766195,0)]⟩
def f31608 : AnnotatedLeaf := [⟨⟨36319863582017012,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨12318632001545417,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7603344961117217,[0, 6, 2, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨13404904771295606,[0, 9, 6, 2, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2410848721952682,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t31608 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (0,0) .done .done)))
def c31688 : Cut := ⟨31688,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f31688 : AnnotatedLeaf := [⟨⟨9311563902658548,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4322591887895943,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16259983012057373,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16898189052000768,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25265266183315302,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t31688 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def c31719 : Cut := ⟨31719,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2690900777353873,-2152720621883098)]⟩
def f31719 : AnnotatedLeaf := [⟨⟨2404636420597890,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5096222898016626,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨7745468621409052,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨37383889434299118,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19427376663605247,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩]
def t31719 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (1,3) .done .done)) .done)
def cuts : List Cut := [c31384,c31394,c31397,c31471,c31482,c31608,c31688,c31719]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31384,t31384,c31384.box),(f31394,t31394,c31394.box),(f31397,t31397,c31397.box),(f31471,t31471,c31471.box),(f31482,t31482,c31482.box),(f31608,t31608,c31608.box),(f31688,t31688,c31688.box),(f31719,t31719,c31719.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31384 : FifthStrict.CornerKernel.rawCheck f31384 t31384 c31384.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31384 : StrictCut c31384 := physical c31384 f31384 t31384 check31384
theorem check31394 : FifthStrict.CornerKernel.rawCheck f31394 t31394 c31394.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31394 : StrictCut c31394 := physical c31394 f31394 t31394 check31394
theorem check31397 : FifthStrict.CornerKernel.rawCheck f31397 t31397 c31397.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31397 : StrictCut c31397 := physical c31397 f31397 t31397 check31397
theorem check31471 : FifthStrict.CornerKernel.rawCheck f31471 t31471 c31471.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31471 : StrictCut c31471 := physical c31471 f31471 t31471 check31471
theorem check31482 : FifthStrict.CornerKernel.rawCheck f31482 t31482 c31482.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31482 : StrictCut c31482 := physical c31482 f31482 t31482 check31482
theorem check31608 : FifthStrict.CornerKernel.rawCheck f31608 t31608 c31608.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31608 : StrictCut c31608 := physical c31608 f31608 t31608 check31608
theorem check31688 : FifthStrict.CornerKernel.rawCheck f31688 t31688 c31688.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31688 : StrictCut c31688 := physical c31688 f31688 t31688 check31688
theorem check31719 : FifthStrict.CornerKernel.rawCheck f31719 t31719 c31719.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31719 : StrictCut c31719 := physical c31719 f31719 t31719 check31719
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31384
  · exact area31394
  · exact area31397
  · exact area31471
  · exact area31482
  · exact area31608
  · exact area31688
  · exact area31719
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0598
