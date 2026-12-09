import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0246
def c26953 : Cut := ⟨26953,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]⟩
def f26953 : AnnotatedLeaf := [⟨⟨27123779179563647,[9, 2, 1, 8, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44933814858364288,[9, 6, 2, 7, 1, 4, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t26953 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done .done) .done)
def c27457 : Cut := ⟨27457,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,16318180760227669),(-8610882487532389,0),(0,2719696793371278),(0,2152720621883097)]⟩
def f27457 : AnnotatedLeaf := [⟨⟨23939993578293649,[0, 2, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨48117600459634286,[0, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t27457 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done .done) .done)
def c27594 : Cut := ⟨27594,[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]⟩
def f27594 : AnnotatedLeaf := [⟨⟨55363505022563054,[0, 9, 2, 3, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨16694089015364881,[0, 5, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t27594 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) .done .done))
def c27627 : Cut := ⟨27627,[(61310060517579817,63668139768255964),(84890853024341283,91965090776369723),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(4079545190056917,10878787173485113),(-12719133081182211,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f27627 : AnnotatedLeaf := [⟨⟨18609785477089845,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨53447808560838090,[0, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t27627 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c27691 : Cut := ⟨27691,[(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12434001902150070,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f27691 : AnnotatedLeaf := [⟨⟨53686417771892275,[4, 0, 9, 8, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18371176266035660,[4, 0, 9, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t27691 : CornerProof.Search := (.branch (1,3) (.branch (0,1) .done .done) .done)
def c27763 : Cut := ⟨27763,[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]⟩
def f27763 : AnnotatedLeaf := [⟨⟨17729596705712190,[0, 2, 8, 3, 1, 6, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨54327997332215745,[0, 2, 8, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t27763 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c27819 : Cut := ⟨27819,[(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(5439393586742556,8159090380113834),(2152720621883097,3229080932824645),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f27819 : AnnotatedLeaf := [⟨⟨15233828541531374,[4, 0, 2, 1]⟩,.terminal⟩,⟨⟨56823765496396561,[0, 2, 3, 1, 4]⟩,.terminal⟩]
def t27819 : CornerProof.Search := (.branch (0,1) .done (.branch (0,0) .done .done))
def c27915 : Cut := ⟨27915,[(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,9518938776799473),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,3229080932824645)]⟩
def f27915 : AnnotatedLeaf := [⟨⟨38430933833682276,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨33626660204245659,[0, 9, 2, 10, 3, 1, 11, 6, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t27915 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done .done) .done)
def cuts : List Cut := [c26953,c27457,c27594,c27627,c27691,c27763,c27819,c27915]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26953,t26953,c26953.box),(f27457,t27457,c27457.box),(f27594,t27594,c27594.box),(f27627,t27627,c27627.box),(f27691,t27691,c27691.box),(f27763,t27763,c27763.box),(f27819,t27819,c27819.box),(f27915,t27915,c27915.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26953 : FifthStrict.CornerKernel.rawCheck f26953 t26953 c26953.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26953 : StrictCut c26953 := physical c26953 f26953 t26953 check26953
theorem check27457 : FifthStrict.CornerKernel.rawCheck f27457 t27457 c27457.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27457 : StrictCut c27457 := physical c27457 f27457 t27457 check27457
theorem check27594 : FifthStrict.CornerKernel.rawCheck f27594 t27594 c27594.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27594 : StrictCut c27594 := physical c27594 f27594 t27594 check27594
theorem check27627 : FifthStrict.CornerKernel.rawCheck f27627 t27627 c27627.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27627 : StrictCut c27627 := physical c27627 f27627 t27627 check27627
theorem check27691 : FifthStrict.CornerKernel.rawCheck f27691 t27691 c27691.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27691 : StrictCut c27691 := physical c27691 f27691 t27691 check27691
theorem check27763 : FifthStrict.CornerKernel.rawCheck f27763 t27763 c27763.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27763 : StrictCut c27763 := physical c27763 f27763 t27763 check27763
theorem check27819 : FifthStrict.CornerKernel.rawCheck f27819 t27819 c27819.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27819 : StrictCut c27819 := physical c27819 f27819 t27819 check27819
theorem check27915 : FifthStrict.CornerKernel.rawCheck f27915 t27915 c27915.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27915 : StrictCut c27915 := physical c27915 f27915 t27915 check27915
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26953
  · exact area27457
  · exact area27594
  · exact area27627
  · exact area27691
  · exact area27763
  · exact area27819
  · exact area27915
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0246
