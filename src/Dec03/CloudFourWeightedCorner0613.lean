import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0613
def c16165 : Cut := ⟨16165,[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-10878787173485114,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f16165 : AnnotatedLeaf := [⟨⟨2634994030963410,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17015820641325309,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨24980317190861207,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11255093630142071,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3585799821909792,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12585568722726144,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t16165 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) (.branch (1,1) .done .done) .done))
def c16462 : Cut := ⟨16462,[(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,14148475504056880),(1359848396685639,2719696793371278),(0,4305441243766194),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f16462 : AnnotatedLeaf := [⟨⟨543048583239807,[0, 8, 3, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨277915043612721,[0, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨35481825656329610,[0, 8, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨32161339085686613,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨2052206116917510,[8, 1, 4, 7, 9]⟩,.terminal⟩,⟨⟨1541259552141672,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t16462 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) .done (.branch (0,0) .done .done)))
def c16625 : Cut := ⟨16625,[(66026219018932111,75458536021636699),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(-4079545190056918,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16625 : AnnotatedLeaf := [⟨⟨3306162955473487,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31851970478252972,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7717332284947730,[0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3374081128896394,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18818591792546540,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6989455397810811,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t16625 : CornerProof.Search := (.branch (2,0) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c16852 : Cut := ⟨16852,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,14148475504056880),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f16852 : AnnotatedLeaf := [⟨⟨25187562253453718,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩,⟨⟨4352906450003012,[0, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20549252318485293,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1523528339959028,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17559976965959369,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2884367710067513,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t16852 : CornerProof.Search := (.branch (2,3) (.branch (2,2) (.branch (0,1) .done .done) .done) .done)
def c16876 : Cut := ⟨16876,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(0,538180155470774)]⟩
def f16876 : AnnotatedLeaf := [⟨⟨2769542925046934,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2800720876924036,[12, 0, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨18206311031098983,[5, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨21513557090881863,[4, 0, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨11787397129063386,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨14980064984912731,[6, 2, 7, 1, 4, 0]⟩,.terminal⟩]
def t16876 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done))
def c16877 : Cut := ⟨16877,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(0,538180155470774)]⟩
def f16877 : AnnotatedLeaf := [⟨⟨2769542925046934,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2800720876924036,[12, 0, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨18206311031098983,[5, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨21513557090881863,[4, 0, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨11787397129063386,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨14980064984912731,[6, 2, 7, 1, 4, 0]⟩,.terminal⟩]
def t16877 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done))
def c17437 : Cut := ⟨17437,[(16506554754733027,18864634005409174),(311266461089251372,339563412097365133),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,14914480813970325),(-10878787173485114,0),(-2152720621883098,0)]⟩
def f17437 : AnnotatedLeaf := [⟨⟨11737409251082403,[2, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨14729438425690400,[2, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨321012185925732,[2, 7, 10, 1, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10136001713529057,[2, 10, 1, 4, 6]⟩,.terminal⟩,⟨⟨1601785263461293,[9, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨33531947198239048,[4, 9, 10, 1, 11]⟩,.terminal⟩]
def t17437 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
def c17488 : Cut := ⟨17488,[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f17488 : AnnotatedLeaf := [⟨⟨6060871594284363,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7807522956262330,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2151381789634490,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28858889193707509,[0, 9, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23129603516366418,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4049324987672822,[0, 9, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t17488 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) (.branch (1,0) .done .done) .done))
def cuts : List Cut := [c16165,c16462,c16625,c16852,c16876,c16877,c17437,c17488]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16165,t16165,c16165.box),(f16462,t16462,c16462.box),(f16625,t16625,c16625.box),(f16852,t16852,c16852.box),(f16876,t16876,c16876.box),(f16877,t16877,c16877.box),(f17437,t17437,c17437.box),(f17488,t17488,c17488.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16165 : FifthStrict.CornerKernel.rawCheck f16165 t16165 c16165.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16165 : StrictCut c16165 := physical c16165 f16165 t16165 check16165
theorem check16462 : FifthStrict.CornerKernel.rawCheck f16462 t16462 c16462.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16462 : StrictCut c16462 := physical c16462 f16462 t16462 check16462
theorem check16625 : FifthStrict.CornerKernel.rawCheck f16625 t16625 c16625.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16625 : StrictCut c16625 := physical c16625 f16625 t16625 check16625
theorem check16852 : FifthStrict.CornerKernel.rawCheck f16852 t16852 c16852.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16852 : StrictCut c16852 := physical c16852 f16852 t16852 check16852
theorem check16876 : FifthStrict.CornerKernel.rawCheck f16876 t16876 c16876.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16876 : StrictCut c16876 := physical c16876 f16876 t16876 check16876
theorem check16877 : FifthStrict.CornerKernel.rawCheck f16877 t16877 c16877.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16877 : StrictCut c16877 := physical c16877 f16877 t16877 check16877
theorem check17437 : FifthStrict.CornerKernel.rawCheck f17437 t17437 c17437.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17437 : StrictCut c17437 := physical c17437 f17437 t17437 check17437
theorem check17488 : FifthStrict.CornerKernel.rawCheck f17488 t17488 c17488.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17488 : StrictCut c17488 := physical c17488 f17488 t17488 check17488
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16165
  · exact area16462
  · exact area16625
  · exact area16852
  · exact area16876
  · exact area16877
  · exact area17437
  · exact area17488
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0613
