import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0329
def c16146 : Cut := ⟨16146,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,1768559438007110),(-13598483966856393,-12918559768513574),(-7534522176590841,-6458161865649292),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f16146 : AnnotatedLeaf := [⟨⟨3946788260385275,[12, 0, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨5877689595028182,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨57886511749923741,[12, 0, 6, 2, 7, 10, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨4346604432590736,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t16146 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c16147 : Cut := ⟨16147,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,1768559438007110),(-12918559768513574,-12238635570170754),(-7515604896428063,-6458161865649292),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f16147 : AnnotatedLeaf := [⟨⟨6204709726972015,[6, 2, 10, 1, 12, 0]⟩,.terminal⟩,⟨⟨37872882499618851,[0, 6, 2, 1, 8, 12]⟩,.terminal⟩,⟨⟨27530586956003421,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨449414855333648,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t16147 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done .done))
def c16195 : Cut := ⟨16195,[(2358079250676146,4716158501352293),(435065621749749076,438602740625763297),(0,14148475504056880),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-11922488100504911),(12916323731298582,17143333166258254),(-5439393586742557,0),(0,8174682562599732)]⟩
def f16195 : AnnotatedLeaf := [⟨⟨19581091508474024,[4, 2, 0, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2425063667643732,[0, 6, 10, 1, 7, 8, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5410683895722807,[0, 6, 1, 11, 7, 8, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨44640754966087372,[0, 6, 10, 1, 11, 7, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t16195 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c16259 : Cut := ⟨16259,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f16259 : AnnotatedLeaf := [⟨⟨28595571606631796,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21907934766721349,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5956582572436548,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15597505092138242,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t16259 : CornerProof.Search := (.branch (0,1) (.branch (0,3) .done .done) .done)
def c16337 : Cut := ⟨16337,[(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-12916323731298583,-10763603109415486),(-21757574346970227,-10878787173485114),(-16287281743328266,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16337 : AnnotatedLeaf := [⟨⟨8988707753912677,[2, 1, 4, 0, 9]⟩,.terminal⟩,⟨⟨14013822483725304,[5, 6, 10, 1, 11, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19561560494221265,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29493503306068688,[2, 10, 1, 4, 0, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t16337 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c16341 : Cut := ⟨16341,[(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f16341 : AnnotatedLeaf := [⟨⟨27712031408843406,[0, 9, 2, 10, 1, 3, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨489204842099404,[0, 9, 2, 1, 3, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨489204842099404,[0, 8, 2, 10, 1, 3, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨43367152944885719,[0, 8, 2, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t16341 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c16463 : Cut := ⟨16463,[(14148475504056880,18864634005409174),(113187804032455044,141484755040568805),(0,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,8610882487532388),(0,16318180760227669),(0,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]⟩
def f16463 : AnnotatedLeaf := [⟨⟨31507759485344,[0, 9, 8, 10, 1, 4]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25110122893812440,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14003984488429113,[0, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨32911978896201037,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t16463 : CornerProof.Search := (.branch (0,3) (.branch (0,0) .done .done) .done)
def c16478 : Cut := ⟨16478,[(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,4079545190056917),(1076360310941548,3229080932824645)]⟩
def f16478 : AnnotatedLeaf := [⟨⟨20482675476558232,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨169106346955278,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨25477253428021799,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩,⟨⟨25928558786392626,[0, 9, 8, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t16478 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def cuts : List Cut := [c16146,c16147,c16195,c16259,c16337,c16341,c16463,c16478]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16146,t16146,c16146.box),(f16147,t16147,c16147.box),(f16195,t16195,c16195.box),(f16259,t16259,c16259.box),(f16337,t16337,c16337.box),(f16341,t16341,c16341.box),(f16463,t16463,c16463.box),(f16478,t16478,c16478.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16146 : FifthStrict.CornerKernel.rawCheck f16146 t16146 c16146.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16146 : StrictCut c16146 := physical c16146 f16146 t16146 check16146
theorem check16147 : FifthStrict.CornerKernel.rawCheck f16147 t16147 c16147.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16147 : StrictCut c16147 := physical c16147 f16147 t16147 check16147
theorem check16195 : FifthStrict.CornerKernel.rawCheck f16195 t16195 c16195.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16195 : StrictCut c16195 := physical c16195 f16195 t16195 check16195
theorem check16259 : FifthStrict.CornerKernel.rawCheck f16259 t16259 c16259.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16259 : StrictCut c16259 := physical c16259 f16259 t16259 check16259
theorem check16337 : FifthStrict.CornerKernel.rawCheck f16337 t16337 c16337.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16337 : StrictCut c16337 := physical c16337 f16337 t16337 check16337
theorem check16341 : FifthStrict.CornerKernel.rawCheck f16341 t16341 c16341.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16341 : StrictCut c16341 := physical c16341 f16341 t16341 check16341
theorem check16463 : FifthStrict.CornerKernel.rawCheck f16463 t16463 c16463.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16463 : StrictCut c16463 := physical c16463 f16463 t16463 check16463
theorem check16478 : FifthStrict.CornerKernel.rawCheck f16478 t16478 c16478.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16478 : StrictCut c16478 := physical c16478 f16478 t16478 check16478
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16146
  · exact area16147
  · exact area16195
  · exact area16259
  · exact area16337
  · exact area16341
  · exact area16463
  · exact area16478
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0329
