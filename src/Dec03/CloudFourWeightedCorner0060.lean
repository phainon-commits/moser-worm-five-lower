import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0060
def c21058 : Cut := ⟨21058,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5099431487571146,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,3059658892542687),(-2152720621883098,-1076360310941549)]⟩
def f21058 : AnnotatedLeaf := [⟨⟨11217745591436367,[0, 5, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨472689818495869,[0, 9, 5, 10, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨60367158627995698,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.rotate 6 .terminal)⟩]
def t21058 : CornerProof.Search := (.branch (1,1) .done .done)
def c21116 : Cut := ⟨21116,[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-6137171224944176,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f21116 : AnnotatedLeaf := [⟨⟨8471061860003598,[5, 6, 1, 9, 10, 11]⟩,.terminal⟩,⟨⟨41569147834582086,[5, 6, 12, 1, 7, 4, 11]⟩,(.rotate 6 .terminal)⟩,⟨⟨22017384343342251,[2, 1, 9, 7, 4, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t21116 : CornerProof.Search := (.branch (1,0) .done .done)
def c21119 : Cut := ⟨21119,[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-6223362195476704,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5601204678762246),(-8159090380113836,-5439393586742557),(2152720621883097,3986370937942190)]⟩
def f21119 : AnnotatedLeaf := [⟨⟨8471061860003598,[5, 6, 1, 9, 10, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨41569147834582086,[5, 6, 12, 1, 7, 4, 11]⟩,(.rotate 6 .terminal)⟩,⟨⟨22017384343342251,[2, 1, 9, 7, 4, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t21119 : CornerProof.Search := (.branch (1,0) .done .done)
def c21132 : Cut := ⟨21132,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(-17198957305399892,-8610882487532389),(0,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,0)]⟩
def f21132 : AnnotatedLeaf := [⟨⟨1574390983820705,[0, 8, 5, 1, 10]⟩,.terminal⟩,⟨⟨34227684525665483,[0, 11, 5, 12, 1, 7, 10]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨36255518528441746,[0, 5, 12, 1, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩]
def t21132 : CornerProof.Search := (.branch (1,0) .done .done)
def c21192 : Cut := ⟨21192,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f21192 : AnnotatedLeaf := [⟨⟨14089994652454215,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19885935555564714,[7, 0, 2, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨38081663829909006,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t21192 : CornerProof.Search := (.branch (0,3) .done .done)
def c21533 : Cut := ⟨21533,[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,-1139583643950426),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f21533 : AnnotatedLeaf := [⟨⟨39345594885990081,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1070980202740300,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨31641018949197553,[0, 9, 6, 2, 7, 1, 11, 3, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t21533 : CornerProof.Search := (.branch (2,1) .done .done)
def c21764 : Cut := ⟨21764,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-1619600350665666),(0,5439393586742556),(-4305441243766195,0)]⟩
def f21764 : AnnotatedLeaf := [⟨⟨22925682133635754,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨11425483671880042,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨37706428232412138,[0, 2, 1, 4]⟩,.terminal⟩]
def t21764 : CornerProof.Search := (.branch (1,1) .done .done)
def c21811 : Cut := ⟨21811,[(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,2152720621883097)]⟩
def f21811 : AnnotatedLeaf := [⟨⟨4168976698679721,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24287961717515436,[0, 9, 6, 2, 3, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨43600655621732778,[0, 6, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t21811 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c21058,c21116,c21119,c21132,c21192,c21533,c21764,c21811]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21058,t21058,c21058.box),(f21116,t21116,c21116.box),(f21119,t21119,c21119.box),(f21132,t21132,c21132.box),(f21192,t21192,c21192.box),(f21533,t21533,c21533.box),(f21764,t21764,c21764.box),(f21811,t21811,c21811.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21058 : FifthStrict.CornerKernel.rawCheck f21058 t21058 c21058.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21058 : StrictCut c21058 := physical c21058 f21058 t21058 check21058
theorem check21116 : FifthStrict.CornerKernel.rawCheck f21116 t21116 c21116.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21116 : StrictCut c21116 := physical c21116 f21116 t21116 check21116
theorem check21119 : FifthStrict.CornerKernel.rawCheck f21119 t21119 c21119.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21119 : StrictCut c21119 := physical c21119 f21119 t21119 check21119
theorem check21132 : FifthStrict.CornerKernel.rawCheck f21132 t21132 c21132.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21132 : StrictCut c21132 := physical c21132 f21132 t21132 check21132
theorem check21192 : FifthStrict.CornerKernel.rawCheck f21192 t21192 c21192.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21192 : StrictCut c21192 := physical c21192 f21192 t21192 check21192
theorem check21533 : FifthStrict.CornerKernel.rawCheck f21533 t21533 c21533.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21533 : StrictCut c21533 := physical c21533 f21533 t21533 check21533
theorem check21764 : FifthStrict.CornerKernel.rawCheck f21764 t21764 c21764.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21764 : StrictCut c21764 := physical c21764 f21764 t21764 check21764
theorem check21811 : FifthStrict.CornerKernel.rawCheck f21811 t21811 c21811.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21811 : StrictCut c21811 := physical c21811 f21811 t21811 check21811
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21058
  · exact area21116
  · exact area21119
  · exact area21132
  · exact area21192
  · exact area21533
  · exact area21764
  · exact area21811
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0060
