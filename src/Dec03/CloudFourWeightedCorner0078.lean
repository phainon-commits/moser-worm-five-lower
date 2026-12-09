import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0078
def c32543 : Cut := ⟨32543,[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f32543 : AnnotatedLeaf := [⟨⟨1818730502983163,[4, 0, 2, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨46221123992024652,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨24017739542920119,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t32543 : CornerProof.Search := (.branch (2,3) .done .done)
def c32644 : Cut := ⟨32644,[(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f32644 : AnnotatedLeaf := [⟨⟨12614363429121289,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27603711290663486,[0, 9, 8, 3, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨31839519318143159,[0, 9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t32644 : CornerProof.Search := (.branch (1,3) .done .done)
def c32732 : Cut := ⟨32732,[(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8358376825352801),(10878787173485113,16318180760227669),(5315628904374892,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f32732 : AnnotatedLeaf := [⟨⟨19282642428739011,[0, 8, 12, 1, 4, 10]⟩,(.rotate 3 .terminal)⟩,⟨⟨31784192632749709,[8, 3, 1, 6, 4, 0]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20990758976439214,[0, 8, 12, 9, 4, 7]⟩,(.rotate 3 .terminal)⟩]
def t32732 : CornerProof.Search := (.branch (1,1) .done .done)
def c32855 : Cut := ⟨32855,[(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2039772595028460,-679924198342820),(-1076360310941549,0)]⟩
def f32855 : AnnotatedLeaf := [⟨⟨16998123927732119,[2, 1, 11, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10871871229724540,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨44187598880471275,[2, 10, 1, 11, 3, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t32855 : CornerProof.Search := (.branch (1,3) .done .done)
def c32899 : Cut := ⟨32899,[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,4053101314052894)]⟩
def f32899 : AnnotatedLeaf := [⟨⟨28305478425864494,[4, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨30230167533134892,[9, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13521948078928548,[9, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t32899 : CornerProof.Search := (.branch (2,3) .done .done)
def c32908 : Cut := ⟨32908,[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,-428428513415665),(-6799241983428197,-5439393586742557),(0,2152720621883097)]⟩
def f32908 : AnnotatedLeaf := [⟨⟨30348793511719969,[9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3847339481335964,[9, 6, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨37861461044872002,[9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t32908 : CornerProof.Search := (.branch (2,0) .done .done)
def c32960 : Cut := ⟨32960,[(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,-13695266322848),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]⟩
def f32960 : AnnotatedLeaf := [⟨⟨1026961011176064,[5, 0, 9, 2, 1, 8]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨799943561159572,[2, 10, 1, 5, 0, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨70230689465592298,[4, 0, 9, 2, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t32960 : CornerProof.Search := (.branch (2,1) .done .done)
def c33017 : Cut := ⟨33017,[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-2719696793371279,0),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f33017 : AnnotatedLeaf := [⟨⟨30466322185666874,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16886653911345335,[2, 10, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24704617940915726,[0, 9, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33017 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c32543,c32644,c32732,c32855,c32899,c32908,c32960,c33017]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32543,t32543,c32543.box),(f32644,t32644,c32644.box),(f32732,t32732,c32732.box),(f32855,t32855,c32855.box),(f32899,t32899,c32899.box),(f32908,t32908,c32908.box),(f32960,t32960,c32960.box),(f33017,t33017,c33017.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32543 : FifthStrict.CornerKernel.rawCheck f32543 t32543 c32543.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32543 : StrictCut c32543 := physical c32543 f32543 t32543 check32543
theorem check32644 : FifthStrict.CornerKernel.rawCheck f32644 t32644 c32644.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32644 : StrictCut c32644 := physical c32644 f32644 t32644 check32644
theorem check32732 : FifthStrict.CornerKernel.rawCheck f32732 t32732 c32732.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32732 : StrictCut c32732 := physical c32732 f32732 t32732 check32732
theorem check32855 : FifthStrict.CornerKernel.rawCheck f32855 t32855 c32855.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32855 : StrictCut c32855 := physical c32855 f32855 t32855 check32855
theorem check32899 : FifthStrict.CornerKernel.rawCheck f32899 t32899 c32899.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32899 : StrictCut c32899 := physical c32899 f32899 t32899 check32899
theorem check32908 : FifthStrict.CornerKernel.rawCheck f32908 t32908 c32908.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32908 : StrictCut c32908 := physical c32908 f32908 t32908 check32908
theorem check32960 : FifthStrict.CornerKernel.rawCheck f32960 t32960 c32960.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32960 : StrictCut c32960 := physical c32960 f32960 t32960 check32960
theorem check33017 : FifthStrict.CornerKernel.rawCheck f33017 t33017 c33017.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33017 : StrictCut c33017 := physical c33017 f33017 t33017 check33017
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32543
  · exact area32644
  · exact area32732
  · exact area32855
  · exact area32899
  · exact area32908
  · exact area32960
  · exact area33017
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0078
