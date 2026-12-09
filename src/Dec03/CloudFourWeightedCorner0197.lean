import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0197
def c12363 : Cut := ⟨12363,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-29666832041355)]⟩
def f12363 : AnnotatedLeaf := [⟨⟨2303005743751456,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17046819458023454,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3879943028349617,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨17215240177139882,[0, 6, 2, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨15229555829664857,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16383029800998667,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t12363 : CornerProof.Search := (.branch (2,0) .done .done)
def c12395 : Cut := ⟨12395,[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f12395 : AnnotatedLeaf := [⟨⟨22122732617883295,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10726506274737691,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19104803494019871,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13643003238123250,[0, 9, 6, 2, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2232886064344578,[0, 9, 6, 2, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4227662348819248,[6, 2, 7, 10, 1, 11, 3, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t12395 : CornerProof.Search := (.branch (0,0) .done .done)
def c12398 : Cut := ⟨12398,[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f12398 : AnnotatedLeaf := [⟨⟨22122732617883295,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10726506274737691,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19104803494019871,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13643003238123250,[0, 9, 6, 2, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2232886064344578,[0, 9, 6, 2, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4227662348819248,[6, 2, 7, 10, 1, 11, 3, 12, 0]⟩,.terminal⟩]
def t12398 : CornerProof.Search := (.branch (0,0) .done .done)
def c12651 : Cut := ⟨12651,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f12651 : AnnotatedLeaf := [⟨⟨5167525328469037,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4021701929220490,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8767184704430284,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35511865999456632,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8541946284352995,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10047369791998495,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12651 : CornerProof.Search := (.branch (1,3) .done .done)
def c12803 : Cut := ⟨12803,[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-1076360310941549)]⟩
def f12803 : AnnotatedLeaf := [⟨⟨9475072599536177,[4, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22610443634489905,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24098066970852998,[4, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4714275784153472,[4, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨578071095414983,[4, 0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 4 true (.side 2 true) .terminal (.cut 4 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩,⟨⟨10581663953480398,[4, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t12803 : CornerProof.Search := (.branch (0,0) .done .done)
def c12821 : Cut := ⟨12821,[(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,14148475504056880),(-19717801751941769,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12252304355327793,-8963265739656067),(-5439393586742557,-1359848396685640),(-4305441243766195,-613166170130403)]⟩
def f12821 : AnnotatedLeaf := [⟨⟨6369049385655041,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4211070867408162,[4, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13069702918824627,[4, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18800145480836841,[4, 6, 2, 7, 10, 1, 11, 3, 8, 5]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6599368082054467,[4, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23008257303148795,[4, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩]
def t12821 : CornerProof.Search := (.branch (2,3) .done .done)
def c12880 : Cut := ⟨12880,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-8610882487532389,-8072702332061615),(-11218749272656524,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f12880 : AnnotatedLeaf := [⟨⟨12268748907093563,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨990942158105078,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8542588245458279,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4910917211288087,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨29928267729106424,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15416129786876502,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t12880 : CornerProof.Search := (.branch (1,3) .done .done)
def c12891 : Cut := ⟨12891,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f12891 : AnnotatedLeaf := [⟨⟨4068249473576079,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21322955128155025,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22236024787585432,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9194199798944697,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13184784372765263,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2051380476901437,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t12891 : CornerProof.Search := (.branch (0,1) .done .done)
def cuts : List Cut := [c12363,c12395,c12398,c12651,c12803,c12821,c12880,c12891]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12363,t12363,c12363.box),(f12395,t12395,c12395.box),(f12398,t12398,c12398.box),(f12651,t12651,c12651.box),(f12803,t12803,c12803.box),(f12821,t12821,c12821.box),(f12880,t12880,c12880.box),(f12891,t12891,c12891.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12363 : FifthStrict.CornerKernel.rawCheck f12363 t12363 c12363.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12363 : StrictCut c12363 := physical c12363 f12363 t12363 check12363
theorem check12395 : FifthStrict.CornerKernel.rawCheck f12395 t12395 c12395.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12395 : StrictCut c12395 := physical c12395 f12395 t12395 check12395
theorem check12398 : FifthStrict.CornerKernel.rawCheck f12398 t12398 c12398.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12398 : StrictCut c12398 := physical c12398 f12398 t12398 check12398
theorem check12651 : FifthStrict.CornerKernel.rawCheck f12651 t12651 c12651.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12651 : StrictCut c12651 := physical c12651 f12651 t12651 check12651
theorem check12803 : FifthStrict.CornerKernel.rawCheck f12803 t12803 c12803.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12803 : StrictCut c12803 := physical c12803 f12803 t12803 check12803
theorem check12821 : FifthStrict.CornerKernel.rawCheck f12821 t12821 c12821.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12821 : StrictCut c12821 := physical c12821 f12821 t12821 check12821
theorem check12880 : FifthStrict.CornerKernel.rawCheck f12880 t12880 c12880.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12880 : StrictCut c12880 := physical c12880 f12880 t12880 check12880
theorem check12891 : FifthStrict.CornerKernel.rawCheck f12891 t12891 c12891.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12891 : StrictCut c12891 := physical c12891 f12891 t12891 check12891
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12363
  · exact area12395
  · exact area12398
  · exact area12651
  · exact area12803
  · exact area12821
  · exact area12880
  · exact area12891
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0197
