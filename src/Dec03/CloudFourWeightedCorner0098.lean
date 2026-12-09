import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0098
def c10808 : Cut := ⟨10808,[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f10808 : AnnotatedLeaf := [⟨⟨8441968966698755,[0, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19524462670298715,[0, 9, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23755983198875536,[0, 9, 6, 2, 7, 1, 11, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20335179202054928,[0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t10808 : CornerProof.Search := (.branch (1,1) .done .done)
def c11229 : Cut := ⟨11229,[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-1359848396685640,0),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f11229 : AnnotatedLeaf := [⟨⟨21983504065621211,[2, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15786637525726715,[0, 9, 2, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨33724430580242868,[2, 7, 1, 11, 3, 5, 4, 12, 0, 6]⟩,(.cut 2 7 true (.side 11 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨563021866337139,[2, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩]
def t11229 : CornerProof.Search := (.branch (2,0) .done .done)
def c11235 : Cut := ⟨11235,[(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,0),(0,8610882487532388)]⟩
def f11235 : AnnotatedLeaf := [⟨⟨11000066578434342,[5, 0, 7, 1, 11]⟩,.terminal⟩,⟨⟨21283414027869411,[9, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨23688549300785691,[5, 0, 7, 10, 1, 11]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16085564130838490,[7, 1, 5, 12, 0]⟩,.terminal⟩]
def t11235 : CornerProof.Search := (.branch (1,0) .done .done)
def c11294 : Cut := ⟨11294,[(56593902016227524,61310060517579817),(321877817717294032,325414936593308252),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f11294 : AnnotatedLeaf := [⟨⟨34044840868765192,[0, 2, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14373518068074663,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2252158874424180,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21387076226663900,[2, 7, 10, 3, 4, 0, 9]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩]
def t11294 : CornerProof.Search := (.branch (0,0) .done .done)
def c11653 : Cut := ⟨11653,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11653 : AnnotatedLeaf := [⟨⟨6810532789113856,[2, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6946547262331954,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨39597280204921861,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18703233781560262,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11653 : CornerProof.Search := (.branch (2,1) .done .done)
def c11751 : Cut := ⟨11751,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f11751 : AnnotatedLeaf := [⟨⟨23049873541075311,[0, 5, 11, 7, 12]⟩,.terminal⟩,⟨⟨16654195985750445,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8213545673022583,[0, 9, 5, 11, 7]⟩,.terminal⟩,⟨⟨24139978838079595,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t11751 : CornerProof.Search := (.branch (1,0) .done .done)
def c11755 : Cut := ⟨11755,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f11755 : AnnotatedLeaf := [⟨⟨23049873541075311,[0, 5, 11, 7, 12]⟩,.terminal⟩,⟨⟨16654195985750445,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8213545673022583,[0, 9, 5, 11, 7]⟩,.terminal⟩,⟨⟨24139978838079595,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t11755 : CornerProof.Search := (.branch (1,0) .done .done)
def c11758 : Cut := ⟨11758,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]⟩
def f11758 : AnnotatedLeaf := [⟨⟨10135600713018236,[0, 2, 5, 11, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4783236198684462,[0, 9, 5, 3, 7]⟩,.terminal⟩,⟨⟨9649501696847849,[0, 2, 5, 3, 7, 12]⟩,(.cut 1 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨47489255429377387,[0, 5, 6, 3, 7]⟩,.terminal⟩]
def t11758 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c10808,c11229,c11235,c11294,c11653,c11751,c11755,c11758]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10808,t10808,c10808.box),(f11229,t11229,c11229.box),(f11235,t11235,c11235.box),(f11294,t11294,c11294.box),(f11653,t11653,c11653.box),(f11751,t11751,c11751.box),(f11755,t11755,c11755.box),(f11758,t11758,c11758.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10808 : FifthStrict.CornerKernel.rawCheck f10808 t10808 c10808.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10808 : StrictCut c10808 := physical c10808 f10808 t10808 check10808
theorem check11229 : FifthStrict.CornerKernel.rawCheck f11229 t11229 c11229.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11229 : StrictCut c11229 := physical c11229 f11229 t11229 check11229
theorem check11235 : FifthStrict.CornerKernel.rawCheck f11235 t11235 c11235.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11235 : StrictCut c11235 := physical c11235 f11235 t11235 check11235
theorem check11294 : FifthStrict.CornerKernel.rawCheck f11294 t11294 c11294.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11294 : StrictCut c11294 := physical c11294 f11294 t11294 check11294
theorem check11653 : FifthStrict.CornerKernel.rawCheck f11653 t11653 c11653.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11653 : StrictCut c11653 := physical c11653 f11653 t11653 check11653
theorem check11751 : FifthStrict.CornerKernel.rawCheck f11751 t11751 c11751.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11751 : StrictCut c11751 := physical c11751 f11751 t11751 check11751
theorem check11755 : FifthStrict.CornerKernel.rawCheck f11755 t11755 c11755.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11755 : StrictCut c11755 := physical c11755 f11755 t11755 check11755
theorem check11758 : FifthStrict.CornerKernel.rawCheck f11758 t11758 c11758.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11758 : StrictCut c11758 := physical c11758 f11758 t11758 check11758
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10808
  · exact area11229
  · exact area11235
  · exact area11294
  · exact area11653
  · exact area11751
  · exact area11755
  · exact area11758
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0098
