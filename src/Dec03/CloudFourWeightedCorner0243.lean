import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0243
def c20509 : Cut := ⟨20509,[(56593902016227524,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(6799241983428195,8159090380113834),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f20509 : AnnotatedLeaf := [⟨⟨9240961367617028,[0, 9, 2, 7, 10, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨62816632670310907,[0, 6, 2, 7, 10, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t20509 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done .done) .done)
def c20573 : Cut := ⟨20573,[(63668139768255964,66026219018932111),(343100530973379353,367860363105478894),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-13598483966856393),(-15069044353181680,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]⟩
def f20573 : AnnotatedLeaf := [⟨⟨39199158578695076,[4, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32858435459232859,[4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩]
def t20573 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done .done))
def c20758 : Cut := ⟨20758,[(66026219018932111,75458536021636699),(385545957485549994,389083076361564214),(7074237752028440,10611356628042660),(-10878787173485114,-2719696793371279),(-15069044353181680,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f20758 : AnnotatedLeaf := [⟨⟨4660349538100150,[2, 10, 1, 8, 0, 9, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨67397244499827785,[6, 7, 10, 1, 11, 8, 0, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t20758 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done .done) .done)
def c21008 : Cut := ⟨21008,[(56593902016227524,61310060517579817),(28296951008113761,42445426512170641),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-16318180760227671,-5439393586742557),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f21008 : AnnotatedLeaf := [⟨⟨43511215862515456,[2, 10, 1, 11, 7, 4, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28546378175412479,[0, 5, 6, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t21008 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done .done) .done)
def c21154 : Cut := ⟨21154,[(61310060517579817,66026219018932111),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,0)]⟩
def f21154 : AnnotatedLeaf := [⟨⟨20031646242887758,[0, 8, 5, 10, 11, 4]⟩,.terminal⟩,⟨⟨52025947795040177,[0, 8, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t21154 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c21328 : Cut := ⟨21328,[(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-8355124145557929,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]⟩
def f21328 : AnnotatedLeaf := [⟨⟨11627422557155543,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨60430171480772392,[8, 1, 6, 0, 7]⟩,.terminal⟩]
def t21328 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done .done))
def c21330 : Cut := ⟨21330,[(0,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,5381801554707742)]⟩
def f21330 : AnnotatedLeaf := [⟨⟨32471322248222750,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨39586271789705185,[12, 0, 2, 5, 1, 11, 6, 4]⟩,.terminal⟩]
def t21330 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done .done))
def c21334 : Cut := ⟨21334,[(0,2358079250676146),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,5381801554707742)]⟩
def f21334 : AnnotatedLeaf := [⟨⟨22899741615954882,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨49157852421973053,[0, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t21334 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done .done))
def cuts : List Cut := [c20509,c20573,c20758,c21008,c21154,c21328,c21330,c21334]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20509,t20509,c20509.box),(f20573,t20573,c20573.box),(f20758,t20758,c20758.box),(f21008,t21008,c21008.box),(f21154,t21154,c21154.box),(f21328,t21328,c21328.box),(f21330,t21330,c21330.box),(f21334,t21334,c21334.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20509 : FifthStrict.CornerKernel.rawCheck f20509 t20509 c20509.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20509 : StrictCut c20509 := physical c20509 f20509 t20509 check20509
theorem check20573 : FifthStrict.CornerKernel.rawCheck f20573 t20573 c20573.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20573 : StrictCut c20573 := physical c20573 f20573 t20573 check20573
theorem check20758 : FifthStrict.CornerKernel.rawCheck f20758 t20758 c20758.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20758 : StrictCut c20758 := physical c20758 f20758 t20758 check20758
theorem check21008 : FifthStrict.CornerKernel.rawCheck f21008 t21008 c21008.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21008 : StrictCut c21008 := physical c21008 f21008 t21008 check21008
theorem check21154 : FifthStrict.CornerKernel.rawCheck f21154 t21154 c21154.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21154 : StrictCut c21154 := physical c21154 f21154 t21154 check21154
theorem check21328 : FifthStrict.CornerKernel.rawCheck f21328 t21328 c21328.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21328 : StrictCut c21328 := physical c21328 f21328 t21328 check21328
theorem check21330 : FifthStrict.CornerKernel.rawCheck f21330 t21330 c21330.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21330 : StrictCut c21330 := physical c21330 f21330 t21330 check21330
theorem check21334 : FifthStrict.CornerKernel.rawCheck f21334 t21334 c21334.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21334 : StrictCut c21334 := physical c21334 f21334 t21334 check21334
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20509
  · exact area20573
  · exact area20758
  · exact area21008
  · exact area21154
  · exact area21328
  · exact area21330
  · exact area21334
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0243
