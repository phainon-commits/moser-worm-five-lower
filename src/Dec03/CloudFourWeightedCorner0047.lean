import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0047
def c11432 : Cut := ⟨11432,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(-21757574346970227,-16318180760227671),(-13454503886769358,-12916323731298583),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11432 : AnnotatedLeaf := [⟨⟨21190865509155925,[5, 9, 6, 2, 1, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨41757512077947158,[4, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨9109216450824851,[4, 6, 2, 7, 1, 11, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t11432 : CornerProof.Search := (.branch (1,0) .done .done)
def c11623 : Cut := ⟨11623,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7466522145673188,-6458161865649292),(-11898673470999344,-11558711371827934),(-8341792409797002,-8207247370929309),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f11623 : AnnotatedLeaf := [⟨⟨646312014869504,[6, 2, 7, 1, 12, 9]⟩,.terminal⟩,⟨⟨5848614716121848,[12, 9, 6, 2, 1]⟩,.terminal⟩,⟨⟨65562667306936583,[9, 6, 2, 7, 1, 8, 4, 12]⟩,.terminal⟩]
def t11623 : CornerProof.Search := (.branch (2,0) .done .done)
def c11640 : Cut := ⟨11640,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f11640 : AnnotatedLeaf := [⟨⟨11508674380369612,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨15890787137977576,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨44658132519580747,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t11640 : CornerProof.Search := (.branch (2,3) .done .done)
def c11641 : Cut := ⟨11641,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f11641 : AnnotatedLeaf := [⟨⟨11508674380369612,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨15890787137977576,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨44658132519580747,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t11641 : CornerProof.Search := (.branch (2,3) .done .done)
def c11645 : Cut := ⟨11645,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f11645 : AnnotatedLeaf := [⟨⟨4775634266628649,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29273686600917910,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨38008273170381376,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t11645 : CornerProof.Search := (.branch (2,1) .done .done)
def c11834 : Cut := ⟨11834,[(61310060517579817,62489100142917890),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def f11834 : AnnotatedLeaf := [⟨⟨43437843765227338,[0, 9, 7, 2, 10, 3, 1, 11, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15494648800866459,[0, 7, 2, 10, 3, 1, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13125101471834137,[0, 9, 7, 8, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11834 : CornerProof.Search := (.branch (1,0) .done .done)
def c11861 : Cut := ⟨11861,[(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(13598483966856391,14958332363542030),(9687242798473936,10225422953944710),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f11861 : AnnotatedLeaf := [⟨⟨15279616386741271,[0, 9, 2, 10, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10333030162001250,[0, 8, 10, 3, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨46444947489185413,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t11861 : CornerProof.Search := (.branch (1,1) .done .done)
def c11867 : Cut := ⟨11867,[(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(14958332363542030,16318180760227669),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]⟩
def f11867 : AnnotatedLeaf := [⟨⟨16049429425241855,[0, 9, 2, 10, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9932723493753173,[0, 8, 10, 3, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨46075441118932907,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t11867 : CornerProof.Search := (.branch (2,1) .done .done)
def cuts : List Cut := [c11432,c11623,c11640,c11641,c11645,c11834,c11861,c11867]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11432,t11432,c11432.box),(f11623,t11623,c11623.box),(f11640,t11640,c11640.box),(f11641,t11641,c11641.box),(f11645,t11645,c11645.box),(f11834,t11834,c11834.box),(f11861,t11861,c11861.box),(f11867,t11867,c11867.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11432 : FifthStrict.CornerKernel.rawCheck f11432 t11432 c11432.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11432 : StrictCut c11432 := physical c11432 f11432 t11432 check11432
theorem check11623 : FifthStrict.CornerKernel.rawCheck f11623 t11623 c11623.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11623 : StrictCut c11623 := physical c11623 f11623 t11623 check11623
theorem check11640 : FifthStrict.CornerKernel.rawCheck f11640 t11640 c11640.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11640 : StrictCut c11640 := physical c11640 f11640 t11640 check11640
theorem check11641 : FifthStrict.CornerKernel.rawCheck f11641 t11641 c11641.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11641 : StrictCut c11641 := physical c11641 f11641 t11641 check11641
theorem check11645 : FifthStrict.CornerKernel.rawCheck f11645 t11645 c11645.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11645 : StrictCut c11645 := physical c11645 f11645 t11645 check11645
theorem check11834 : FifthStrict.CornerKernel.rawCheck f11834 t11834 c11834.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11834 : StrictCut c11834 := physical c11834 f11834 t11834 check11834
theorem check11861 : FifthStrict.CornerKernel.rawCheck f11861 t11861 c11861.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11861 : StrictCut c11861 := physical c11861 f11861 t11861 check11861
theorem check11867 : FifthStrict.CornerKernel.rawCheck f11867 t11867 c11867.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11867 : StrictCut c11867 := physical c11867 f11867 t11867 check11867
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11432
  · exact area11623
  · exact area11640
  · exact area11641
  · exact area11645
  · exact area11834
  · exact area11861
  · exact area11867
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0047
