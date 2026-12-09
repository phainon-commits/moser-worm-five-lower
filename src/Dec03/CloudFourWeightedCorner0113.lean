import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0113
def c20013 : Cut := ⟨20013,[(61310060517579817,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-12091148987413847,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1614540466412324)]⟩
def f20013 : AnnotatedLeaf := [⟨⟨18311551561330630,[0, 8, 5, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18491237548357745,[5, 10, 11, 7, 12, 0, 9, 2]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨21067090234321938,[0, 5, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14187714693917622,[0, 9, 8, 5, 10, 11, 7]⟩,(.rotate 4 .terminal)⟩]
def t20013 : CornerProof.Search := (.branch (2,0) .done .done)
def c20212 : Cut := ⟨20212,[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f20212 : AnnotatedLeaf := [⟨⟨831467030000376,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨39444026679753828,[0, 9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8941129583651151,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22840970744522579,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t20212 : CornerProof.Search := (.branch (0,3) .done .done)
def c20232 : Cut := ⟨20232,[(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f20232 : AnnotatedLeaf := [⟨⟨47245065934125,[0, 9, 2, 8, 5, 1, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13644221587923243,[0, 9, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨31225348737209460,[0, 9, 2, 8, 3, 1, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨27140778646861105,[0, 9, 2, 8, 5, 10, 1, 6, 4, 7]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩]
def t20232 : CornerProof.Search := (.branch (1,0) .done .done)
def c20248 : Cut := ⟨20248,[(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def f20248 : AnnotatedLeaf := [⟨⟨23177038621305625,[0, 7, 2, 10, 3, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13041799781524647,[0, 9, 2, 10, 1, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨15620448085964730,[0, 2, 10, 1, 11, 4, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20218307549132932,[0, 9, 8, 10, 1, 11, 4, 6, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t20248 : CornerProof.Search := (.branch (0,0) .done .done)
def c20453 : Cut := ⟨20453,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f20453 : AnnotatedLeaf := [⟨⟨3752441078739674,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12947299934828500,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27822844010390410,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27535009013969350,[0, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t20453 : CornerProof.Search := (.branch (1,0) .done .done)
def c20456 : Cut := ⟨20456,[(61310060517579817,63668139768255964),(325414936593308252,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-10878787173485114,0),(-6458161865649292,-2152720621883098),(0,1359848396685639),(-1076360310941549,0)]⟩
def f20456 : AnnotatedLeaf := [⟨⟨16680112347457202,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6011647682751992,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22352276745082450,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27013557262636290,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t20456 : CornerProof.Search := (.branch (1,3) .done .done)
def c20480 : Cut := ⟨20480,[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,0)]⟩
def f20480 : AnnotatedLeaf := [⟨⟨9806622271841234,[2, 7, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10026817164739027,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27852421895537879,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.rotate 8 .terminal)⟩,⟨⟨24371732705809794,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 1 5 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 4 true) .terminal .terminal))⟩]
def t20480 : CornerProof.Search := (.branch (2,3) .done .done)
def c20543 : Cut := ⟨20543,[(62489100142917890,63668139768255964),(311266461089251372,325414936593308252),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-2152720621883098,0)]⟩
def f20543 : AnnotatedLeaf := [⟨⟨11970584682998367,[0, 2, 10, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2412068371201436,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34754667614295778,[2, 10, 3, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22920273369432353,[2, 3, 4, 12, 0]⟩,.terminal⟩]
def t20543 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c20013,c20212,c20232,c20248,c20453,c20456,c20480,c20543]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20013,t20013,c20013.box),(f20212,t20212,c20212.box),(f20232,t20232,c20232.box),(f20248,t20248,c20248.box),(f20453,t20453,c20453.box),(f20456,t20456,c20456.box),(f20480,t20480,c20480.box),(f20543,t20543,c20543.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20013 : FifthStrict.CornerKernel.rawCheck f20013 t20013 c20013.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20013 : StrictCut c20013 := physical c20013 f20013 t20013 check20013
theorem check20212 : FifthStrict.CornerKernel.rawCheck f20212 t20212 c20212.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20212 : StrictCut c20212 := physical c20212 f20212 t20212 check20212
theorem check20232 : FifthStrict.CornerKernel.rawCheck f20232 t20232 c20232.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20232 : StrictCut c20232 := physical c20232 f20232 t20232 check20232
theorem check20248 : FifthStrict.CornerKernel.rawCheck f20248 t20248 c20248.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20248 : StrictCut c20248 := physical c20248 f20248 t20248 check20248
theorem check20453 : FifthStrict.CornerKernel.rawCheck f20453 t20453 c20453.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20453 : StrictCut c20453 := physical c20453 f20453 t20453 check20453
theorem check20456 : FifthStrict.CornerKernel.rawCheck f20456 t20456 c20456.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20456 : StrictCut c20456 := physical c20456 f20456 t20456 check20456
theorem check20480 : FifthStrict.CornerKernel.rawCheck f20480 t20480 c20480.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20480 : StrictCut c20480 := physical c20480 f20480 t20480 check20480
theorem check20543 : FifthStrict.CornerKernel.rawCheck f20543 t20543 c20543.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20543 : StrictCut c20543 := physical c20543 f20543 t20543 check20543
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20013
  · exact area20212
  · exact area20232
  · exact area20248
  · exact area20453
  · exact area20456
  · exact area20480
  · exact area20543
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0113
