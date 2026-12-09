import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0483
def c11706 : Cut := ⟨11706,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-1359848396685640,-679924198342820),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f11706 : AnnotatedLeaf := [⟨⟨48394391404502100,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13995856593990432,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9667346039435402,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩]
def t11706 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)
def c11707 : Cut := ⟨11707,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-1359848396685640,-679924198342820),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f11707 : AnnotatedLeaf := [⟨⟨2412944300902493,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25906550956021562,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨43738098781003880,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t11707 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (2,0) .done .done)))
def c11752 : Cut := ⟨11752,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]⟩
def f11752 : AnnotatedLeaf := [⟨⟨39511051587864933,[0, 5, 11, 7, 12]⟩,.terminal⟩,⟨⟨27794879367070169,[0, 9, 5, 11, 1, 7]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4751663082992833,[0, 9, 5, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t11752 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)
def c11756 : Cut := ⟨11756,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]⟩
def f11756 : AnnotatedLeaf := [⟨⟨39511051587864933,[0, 5, 11, 7, 12]⟩,.terminal⟩,⟨⟨27794879367070169,[0, 9, 5, 11, 1, 7]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4751663082992833,[0, 9, 5, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t11756 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)
def c11863 : Cut := ⟨11863,[(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(13598483966856391,14958332363542030),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]⟩
def f11863 : AnnotatedLeaf := [⟨⟨16049429425241855,[0, 9, 2, 10, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9932723493753173,[0, 8, 10, 3, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨46075441118932907,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t11863 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done (.branch (0,1) .done .done)))
def c12306 : Cut := ⟨12306,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f12306 : AnnotatedLeaf := [⟨⟨15248666136892506,[6, 2, 10, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨17999557383298744,[2, 7, 10, 1, 3, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨38809370517736685,[6, 2, 7, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t12306 : CornerProof.Search := (.branch (0,3) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)
def c12312 : Cut := ⟨12312,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f12312 : AnnotatedLeaf := [⟨⟨15248666136892506,[6, 2, 10, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨17999557383298744,[2, 7, 10, 1, 3, 12, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨38809370517736685,[6, 2, 7, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t12312 : CornerProof.Search := (.branch (0,3) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)
def c12407 : Cut := ⟨12407,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f12407 : AnnotatedLeaf := [⟨⟨2839441886970724,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨3476138896779778,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨65742013254177433,[0, 9, 6, 2, 7, 1, 3, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t12407 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) (.branch (2,3) .done .done) .done))
def cuts : List Cut := [c11706,c11707,c11752,c11756,c11863,c12306,c12312,c12407]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11706,t11706,c11706.box),(f11707,t11707,c11707.box),(f11752,t11752,c11752.box),(f11756,t11756,c11756.box),(f11863,t11863,c11863.box),(f12306,t12306,c12306.box),(f12312,t12312,c12312.box),(f12407,t12407,c12407.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11706 : FifthStrict.CornerKernel.rawCheck f11706 t11706 c11706.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11706 : StrictCut c11706 := physical c11706 f11706 t11706 check11706
theorem check11707 : FifthStrict.CornerKernel.rawCheck f11707 t11707 c11707.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11707 : StrictCut c11707 := physical c11707 f11707 t11707 check11707
theorem check11752 : FifthStrict.CornerKernel.rawCheck f11752 t11752 c11752.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11752 : StrictCut c11752 := physical c11752 f11752 t11752 check11752
theorem check11756 : FifthStrict.CornerKernel.rawCheck f11756 t11756 c11756.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11756 : StrictCut c11756 := physical c11756 f11756 t11756 check11756
theorem check11863 : FifthStrict.CornerKernel.rawCheck f11863 t11863 c11863.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11863 : StrictCut c11863 := physical c11863 f11863 t11863 check11863
theorem check12306 : FifthStrict.CornerKernel.rawCheck f12306 t12306 c12306.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12306 : StrictCut c12306 := physical c12306 f12306 t12306 check12306
theorem check12312 : FifthStrict.CornerKernel.rawCheck f12312 t12312 c12312.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12312 : StrictCut c12312 := physical c12312 f12312 t12312 check12312
theorem check12407 : FifthStrict.CornerKernel.rawCheck f12407 t12407 c12407.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12407 : StrictCut c12407 := physical c12407 f12407 t12407 check12407
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11706
  · exact area11707
  · exact area11752
  · exact area11756
  · exact area11863
  · exact area12306
  · exact area12312
  · exact area12407
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0483
