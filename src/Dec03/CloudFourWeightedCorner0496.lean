import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0496
def c27177 : Cut := ⟨27177,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-6996342021120067,-6458161865649292),(-14278408165199213,-13598483966856393),(-7534522176590841,-7265432098855454),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f27177 : AnnotatedLeaf := [⟨⟨17281618246458094,[2, 1, 11, 5, 12, 0, 6]⟩,.terminal⟩,⟨⟨24779184605082672,[2, 10, 1, 8, 5, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨29996791186387168,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def t27177 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) .done (.branch (1,0) .done .done)))
def c27191 : Cut := ⟨27191,[(66026219018932111,75458536021636699),(367860363105478894,371397481981493114),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-12724118025537754,-8610882487532389),(-10878787173485114,-9518938776799475),(-15069044353181680,-13992684042240132),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f27191 : AnnotatedLeaf := [⟨⟨49994040160300169,[0, 9, 2, 7, 1, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨4730336124827834,[6, 7, 10, 1, 3, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17333217752799932,[0, 9, 6, 7, 1, 11, 3, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t27191 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) .done (.branch (2,3) .done .done)))
def c27207 : Cut := ⟨27207,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-8072702332061615),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f27207 : AnnotatedLeaf := [⟨⟨12769238905657235,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨40705688458639435,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18582666673631265,[2, 7, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t27207 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))
def c27210 : Cut := ⟨27210,[(70152857707615368,70742377520284405),(344869090411386463,345311230270888240),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-8072702332061615),(-9518938776799475,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f27210 : AnnotatedLeaf := [⟨⟨12769238905657235,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨40705688458639435,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18582666673631265,[2, 7, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t27210 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))
def c27232 : Cut := ⟨27232,[(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,14148475504056880),(-5439393586742557,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-1076360310941549)]⟩
def f27232 : AnnotatedLeaf := [⟨⟨5408989383932421,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5887054338177485,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨60761550315818029,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t27232 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (0,1) .done .done) .done))
def c27261 : Cut := ⟨27261,[(70742377520284405,71921417145622478),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-8430094307546870,-7534522176590841),(-6799241983428197,-6119317785085377),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f27261 : AnnotatedLeaf := [⟨⟨33930923721427856,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11278639363208954,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26848030953291125,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27261 : CornerProof.Search := (.branch (0,3) (.branch (0,0) (.branch (1,0) .done .done) .done) .done)
def c27372 : Cut := ⟨27372,[(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f27372 : AnnotatedLeaf := [⟨⟨26208462573473748,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15388424017645312,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨30460707446808874,[0, 9, 6, 2, 10, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27372 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def c27403 : Cut := ⟨27403,[(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(0,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f27403 : AnnotatedLeaf := [⟨⟨32419688337988868,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨17281069150310456,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨22356836549628611,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t27403 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,0) .done .done) .done))
def cuts : List Cut := [c27177,c27191,c27207,c27210,c27232,c27261,c27372,c27403]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27177,t27177,c27177.box),(f27191,t27191,c27191.box),(f27207,t27207,c27207.box),(f27210,t27210,c27210.box),(f27232,t27232,c27232.box),(f27261,t27261,c27261.box),(f27372,t27372,c27372.box),(f27403,t27403,c27403.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27177 : FifthStrict.CornerKernel.rawCheck f27177 t27177 c27177.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27177 : StrictCut c27177 := physical c27177 f27177 t27177 check27177
theorem check27191 : FifthStrict.CornerKernel.rawCheck f27191 t27191 c27191.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27191 : StrictCut c27191 := physical c27191 f27191 t27191 check27191
theorem check27207 : FifthStrict.CornerKernel.rawCheck f27207 t27207 c27207.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27207 : StrictCut c27207 := physical c27207 f27207 t27207 check27207
theorem check27210 : FifthStrict.CornerKernel.rawCheck f27210 t27210 c27210.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27210 : StrictCut c27210 := physical c27210 f27210 t27210 check27210
theorem check27232 : FifthStrict.CornerKernel.rawCheck f27232 t27232 c27232.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27232 : StrictCut c27232 := physical c27232 f27232 t27232 check27232
theorem check27261 : FifthStrict.CornerKernel.rawCheck f27261 t27261 c27261.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27261 : StrictCut c27261 := physical c27261 f27261 t27261 check27261
theorem check27372 : FifthStrict.CornerKernel.rawCheck f27372 t27372 c27372.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27372 : StrictCut c27372 := physical c27372 f27372 t27372 check27372
theorem check27403 : FifthStrict.CornerKernel.rawCheck f27403 t27403 c27403.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27403 : StrictCut c27403 := physical c27403 f27403 t27403 check27403
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27177
  · exact area27191
  · exact area27207
  · exact area27210
  · exact area27232
  · exact area27261
  · exact area27372
  · exact area27403
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0496
