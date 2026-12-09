import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0799
def c16329 : Cut := ⟨16329,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(11558711371827932,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,4759469388399736),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16329 : AnnotatedLeaf := [⟨⟨17631118546301910,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨54426475491626025,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t16329 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,0) .done (.branch (1,0) .done (.branch (0,0) .done .done)))) .done)
def c16608 : Cut := ⟨16608,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f16608 : AnnotatedLeaf := [⟨⟨53982270400341319,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18075323637586616,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t16608 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done (.branch (0,1) .done (.branch (2,3) .done .done))) .done))
def c16689 : Cut := ⟨16689,[(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]⟩
def f16689 : AnnotatedLeaf := [⟨⟨29759528587650363,[2, 1, 9, 4, 11, 0, 6]⟩,.terminal⟩,⟨⟨42298065450277572,[4, 0, 6, 2, 12, 1, 9, 3]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t16689 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (2,0) (.branch (2,1) (.branch (2,3) .done .done) .done) .done)))
def c17034 : Cut := ⟨17034,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]⟩
def f17034 : AnnotatedLeaf := [⟨⟨27994098366401115,[0, 11, 5, 3, 4]⟩,.terminal⟩,⟨⟨44063495671526820,[0, 2, 9, 1, 7, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩]
def t17034 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) .done (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done .done) .done))))
def c17040 : Cut := ⟨17040,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f17040 : AnnotatedLeaf := [⟨⟨61857617718914560,[0, 5, 3, 7, 10]⟩,.terminal⟩,⟨⟨10199976319013375,[0, 2, 1, 7, 10]⟩,.terminal⟩]
def t17040 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (0,0) (.branch (2,0) .done (.branch (1,3) .done .done)) .done) .done))
def c17380 : Cut := ⟨17380,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-663842114289457),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f17380 : AnnotatedLeaf := [⟨⟨33780920669216491,[0, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨38276673368711444,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17380 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done (.branch (1,3) .done (.branch (0,3) .done .done))) .done))
def c17426 : Cut := ⟨17426,[(0,4716158501352293),(314803579965265592,316572139403272702),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f17426 : AnnotatedLeaf := [⟨⟨32925578148896648,[4, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39132015889031287,[2, 7, 10, 1, 11, 8, 5, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t17426 : CornerProof.Search := (.branch (1,1) .done (.branch (0,0) .done (.branch (0,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)))
def c17460 : Cut := ⟨17460,[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5876247794629078,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4060625568022335,-2152720621883098)]⟩
def f17460 : AnnotatedLeaf := [⟨⟨28806505945774210,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨43251088092153725,[0, 6, 2, 10, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩]
def t17460 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (2,0) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)) .done)
def cuts : List Cut := [c16329,c16608,c16689,c17034,c17040,c17380,c17426,c17460]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16329,t16329,c16329.box),(f16608,t16608,c16608.box),(f16689,t16689,c16689.box),(f17034,t17034,c17034.box),(f17040,t17040,c17040.box),(f17380,t17380,c17380.box),(f17426,t17426,c17426.box),(f17460,t17460,c17460.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16329 : FifthStrict.CornerKernel.rawCheck f16329 t16329 c16329.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16329 : StrictCut c16329 := physical c16329 f16329 t16329 check16329
theorem check16608 : FifthStrict.CornerKernel.rawCheck f16608 t16608 c16608.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16608 : StrictCut c16608 := physical c16608 f16608 t16608 check16608
theorem check16689 : FifthStrict.CornerKernel.rawCheck f16689 t16689 c16689.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16689 : StrictCut c16689 := physical c16689 f16689 t16689 check16689
theorem check17034 : FifthStrict.CornerKernel.rawCheck f17034 t17034 c17034.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17034 : StrictCut c17034 := physical c17034 f17034 t17034 check17034
theorem check17040 : FifthStrict.CornerKernel.rawCheck f17040 t17040 c17040.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17040 : StrictCut c17040 := physical c17040 f17040 t17040 check17040
theorem check17380 : FifthStrict.CornerKernel.rawCheck f17380 t17380 c17380.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17380 : StrictCut c17380 := physical c17380 f17380 t17380 check17380
theorem check17426 : FifthStrict.CornerKernel.rawCheck f17426 t17426 c17426.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17426 : StrictCut c17426 := physical c17426 f17426 t17426 check17426
theorem check17460 : FifthStrict.CornerKernel.rawCheck f17460 t17460 c17460.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17460 : StrictCut c17460 := physical c17460 f17460 t17460 check17460
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16329
  · exact area16608
  · exact area16689
  · exact area17034
  · exact area17040
  · exact area17380
  · exact area17426
  · exact area17460
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0799
