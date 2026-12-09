import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0100
def c12112 : Cut := ⟨12112,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f12112 : AnnotatedLeaf := [⟨⟨9107843609543240,[2, 10, 1, 3, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨22053971010254256,[0, 9, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨8127524974584768,[2, 7, 10, 1, 3, 5, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨32768254443545670,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t12112 : CornerProof.Search := (.branch (2,1) .done .done)
def c12135 : Cut := ⟨12135,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f12135 : AnnotatedLeaf := [⟨⟨532207374090771,[0, 9, 2, 7, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨13753394549194028,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30209038949505151,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27562953165137984,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t12135 : CornerProof.Search := (.branch (2,1) .done .done)
def c12155 : Cut := ⟨12155,[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f12155 : AnnotatedLeaf := [⟨⟨5732321469507194,[0, 6, 2, 10, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11810101312235835,[0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22966520558883968,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31548650697300936,[0, 9, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t12155 : CornerProof.Search := (.branch (1,1) .done .done)
def c12192 : Cut := ⟨12192,[(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,14148475504056880),(-19717801751941769,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12354200278480886,-8802856167840414),(-5439393586742557,-1359848396685640),(-4305441243766195,-578247060059623)]⟩
def f12192 : AnnotatedLeaf := [⟨⟨4750276983113920,[6, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23284137823324198,[4, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨18946517387442922,[4, 9, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨25076661844046895,[4, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t12192 : CornerProof.Search := (.branch (2,0) .done .done)
def c12278 : Cut := ⟨12278,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2376729667348505)]⟩
def f12278 : AnnotatedLeaf := [⟨⟨5115465806446861,[4, 0, 9, 6, 2, 7, 1, 11, 3]⟩,(.rotate 4 .terminal)⟩,⟨⟨18262952533204531,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9437340721282127,[4, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨39241834976994415,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12278 : CornerProof.Search := (.branch (2,1) .done .done)
def c12318 : Cut := ⟨12318,[(66026219018932111,68384298269608258),(342216251254375798,342658391113877575),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-5381801554707744),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f12318 : AnnotatedLeaf := [⟨⟨59525625513227,[4, 0, 6, 2, 1, 11, 8]⟩,(.rotate 2 .terminal)⟩,⟨⟨42781696061506595,[4, 0, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨1556957369519169,[9, 6, 2, 7, 1, 12]⟩,.terminal⟩,⟨⟨27659414981388942,[4, 9, 6, 2, 7, 1]⟩,.terminal⟩]
def t12318 : CornerProof.Search := (.branch (1,0) .done .done)
def c12423 : Cut := ⟨12423,[(70742377520284405,71921417145622478),(342658391113877575,343100530973379353),(3537118876014220,7074237752028440),(-2039772595028460,-1359848396685640),(-8072702332061615,-7534522176590841),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f12423 : AnnotatedLeaf := [⟨⟨34303102741774152,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 2 .terminal)⟩,⟨⟨3752557375944010,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨7612663233005419,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨26389270687204352,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t12423 : CornerProof.Search := (.branch (2,0) .done .done)
def c12444 : Cut := ⟨12444,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f12444 : AnnotatedLeaf := [⟨⟨23893829664500468,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11758547706581400,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨22305273166498222,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14099943500347843,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t12444 : CornerProof.Search := (.branch (1,1) .done .done)
def cuts : List Cut := [c12112,c12135,c12155,c12192,c12278,c12318,c12423,c12444]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12112,t12112,c12112.box),(f12135,t12135,c12135.box),(f12155,t12155,c12155.box),(f12192,t12192,c12192.box),(f12278,t12278,c12278.box),(f12318,t12318,c12318.box),(f12423,t12423,c12423.box),(f12444,t12444,c12444.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12112 : FifthStrict.CornerKernel.rawCheck f12112 t12112 c12112.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12112 : StrictCut c12112 := physical c12112 f12112 t12112 check12112
theorem check12135 : FifthStrict.CornerKernel.rawCheck f12135 t12135 c12135.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12135 : StrictCut c12135 := physical c12135 f12135 t12135 check12135
theorem check12155 : FifthStrict.CornerKernel.rawCheck f12155 t12155 c12155.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12155 : StrictCut c12155 := physical c12155 f12155 t12155 check12155
theorem check12192 : FifthStrict.CornerKernel.rawCheck f12192 t12192 c12192.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12192 : StrictCut c12192 := physical c12192 f12192 t12192 check12192
theorem check12278 : FifthStrict.CornerKernel.rawCheck f12278 t12278 c12278.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12278 : StrictCut c12278 := physical c12278 f12278 t12278 check12278
theorem check12318 : FifthStrict.CornerKernel.rawCheck f12318 t12318 c12318.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12318 : StrictCut c12318 := physical c12318 f12318 t12318 check12318
theorem check12423 : FifthStrict.CornerKernel.rawCheck f12423 t12423 c12423.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12423 : StrictCut c12423 := physical c12423 f12423 t12423 check12423
theorem check12444 : FifthStrict.CornerKernel.rawCheck f12444 t12444 c12444.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12444 : StrictCut c12444 := physical c12444 f12444 t12444 check12444
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12112
  · exact area12135
  · exact area12155
  · exact area12192
  · exact area12278
  · exact area12318
  · exact area12423
  · exact area12444
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0100
