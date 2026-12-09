import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0451
def c11094 : Cut := ⟨11094,[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16292314966271816,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11094 : AnnotatedLeaf := [⟨⟨25531543564925013,[8, 5, 10, 1, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨46526050473002922,[2, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t11094 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done (.branch (2,3) .done .done)) .done)
def c11099 : Cut := ⟨11099,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17149581280237283,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11099 : AnnotatedLeaf := [⟨⟨25531543564925013,[8, 5, 10, 1, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨46526050473002922,[2, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t11099 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done (.branch (1,1) .done .done)) .done)
def c11696 : Cut := ⟨11696,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-10763603109415486,-8796453130034204),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f11696 : AnnotatedLeaf := [⟨⟨22983589129414108,[0, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨49074004908513827,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t11696 : CornerProof.Search := (.branch (2,1) (.branch (1,1) (.branch (2,0) .done .done) .done) .done)
def c11785 : Cut := ⟨11785,[(1179039625338073,2358079250676146),(124683440379501259,125567720098504814),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9283607681870855,9418152720738549),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f11785 : AnnotatedLeaf := [⟨⟨48314163271933806,[4, 7, 12, 0, 2, 8, 5, 10, 1, 11]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨23743430765994129,[4, 7, 0, 2, 8, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩]
def t11785 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) (.branch (0,0) .done .done) .done))
def c12341 : Cut := ⟨12341,[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5919981710178518),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f12341 : AnnotatedLeaf := [⟨⟨25239521518175025,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46818072519752910,[0, 9, 6, 2, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩]
def t12341 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) .done (.branch (0,0) .done .done)))
def c12585 : Cut := ⟨12585,[(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]⟩
def f12585 : AnnotatedLeaf := [⟨⟨41729027927196747,[2, 12, 1, 9, 4, 10, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨30328566110731188,[2, 3, 12, 1, 9, 4, 10, 11]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩]
def t12585 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (2,0) .done .done) .done))
def c12587 : Cut := ⟨12587,[(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]⟩
def f12587 : AnnotatedLeaf := [⟨⟨41729027927196747,[2, 12, 1, 9, 4, 10, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨30328566110731188,[2, 3, 12, 1, 9, 4, 10, 11]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩]
def t12587 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (2,0) .done .done) .done))
def c12748 : Cut := ⟨12748,[(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-17678029156913310,-16318180760227671),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-203310501578013)]⟩
def f12748 : AnnotatedLeaf := [⟨⟨29361555720757986,[2, 7, 10, 1, 4, 9, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42696038317169949,[4, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t12748 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,0) .done .done)) .done)
def cuts : List Cut := [c11094,c11099,c11696,c11785,c12341,c12585,c12587,c12748]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11094,t11094,c11094.box),(f11099,t11099,c11099.box),(f11696,t11696,c11696.box),(f11785,t11785,c11785.box),(f12341,t12341,c12341.box),(f12585,t12585,c12585.box),(f12587,t12587,c12587.box),(f12748,t12748,c12748.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11094 : FifthStrict.CornerKernel.rawCheck f11094 t11094 c11094.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11094 : StrictCut c11094 := physical c11094 f11094 t11094 check11094
theorem check11099 : FifthStrict.CornerKernel.rawCheck f11099 t11099 c11099.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11099 : StrictCut c11099 := physical c11099 f11099 t11099 check11099
theorem check11696 : FifthStrict.CornerKernel.rawCheck f11696 t11696 c11696.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11696 : StrictCut c11696 := physical c11696 f11696 t11696 check11696
theorem check11785 : FifthStrict.CornerKernel.rawCheck f11785 t11785 c11785.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11785 : StrictCut c11785 := physical c11785 f11785 t11785 check11785
theorem check12341 : FifthStrict.CornerKernel.rawCheck f12341 t12341 c12341.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12341 : StrictCut c12341 := physical c12341 f12341 t12341 check12341
theorem check12585 : FifthStrict.CornerKernel.rawCheck f12585 t12585 c12585.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12585 : StrictCut c12585 := physical c12585 f12585 t12585 check12585
theorem check12587 : FifthStrict.CornerKernel.rawCheck f12587 t12587 c12587.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12587 : StrictCut c12587 := physical c12587 f12587 t12587 check12587
theorem check12748 : FifthStrict.CornerKernel.rawCheck f12748 t12748 c12748.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12748 : StrictCut c12748 := physical c12748 f12748 t12748 check12748
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11094
  · exact area11099
  · exact area11696
  · exact area11785
  · exact area12341
  · exact area12585
  · exact area12587
  · exact area12748
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0451
