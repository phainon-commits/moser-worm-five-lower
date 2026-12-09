import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0379
def c11280 : Cut := ⟨11280,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]⟩
def f11280 : AnnotatedLeaf := [⟨⟨3988042750169506,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19743332804073453,[0, 2, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8162506710867273,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19844650537193304,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20319061235624397,[0, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t11280 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) .done .done))
def c11433 : Cut := ⟨11433,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-15069044353181680,-12916323731298583),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11433 : AnnotatedLeaf := [⟨⟨13922090023916797,[2, 7, 10, 1, 5, 0, 9, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13830653620734843,[0, 9, 6, 2, 10, 1, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6419215751297323,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18959828389576594,[0, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18925806252402377,[2, 7, 10, 1, 11, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t11433 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def c11738 : Cut := ⟨11738,[(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]⟩
def f11738 : AnnotatedLeaf := [⟨⟨5232292711602959,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨35515580784602069,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3742012683805282,[0, 9, 2, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨4634373568083011,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22933334289834612,[0, 9, 8, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11738 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) .done .done))
def c11746 : Cut := ⟨11746,[(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f11746 : AnnotatedLeaf := [⟨⟨13099052769480460,[2, 5, 10, 11, 7, 12, 0]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨11996890364598349,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9378613700705008,[0, 9, 2, 10, 1, 3, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17277947975627824,[2, 10, 11, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨20305089227516293,[0, 8, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t11746 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done .done) .done)
def c11910 : Cut := ⟨11910,[(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f11910 : AnnotatedLeaf := [⟨⟨1769002548531272,[2, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21164893214076083,[2, 7, 10, 1, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9776860900236501,[2, 1, 8, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26468448508281950,[2, 7, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12878388866802127,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t11910 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) .done .done))
def c12207 : Cut := ⟨12207,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f12207 : AnnotatedLeaf := [⟨⟨15094690947936470,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13110843638749533,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨31242508964999217,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8509231344026241,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨4100319142216472,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12207 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c12377 : Cut := ⟨12377,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f12377 : AnnotatedLeaf := [⟨⟨1984761359767308,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14190837814158414,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12521333688511405,[0, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24052875834579329,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19307785340911477,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t12377 : CornerProof.Search := (.branch (1,3) (.branch (2,1) .done .done) .done)
def c12384 : Cut := ⟨12384,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f12384 : AnnotatedLeaf := [⟨⟨4927201651079907,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13125799336507293,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨30722146058460637,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12770770922164075,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10511676069716022,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩]
def t12384 : CornerProof.Search := (.branch (1,3) (.branch (2,1) .done .done) .done)
def cuts : List Cut := [c11280,c11433,c11738,c11746,c11910,c12207,c12377,c12384]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11280,t11280,c11280.box),(f11433,t11433,c11433.box),(f11738,t11738,c11738.box),(f11746,t11746,c11746.box),(f11910,t11910,c11910.box),(f12207,t12207,c12207.box),(f12377,t12377,c12377.box),(f12384,t12384,c12384.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11280 : FifthStrict.CornerKernel.rawCheck f11280 t11280 c11280.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11280 : StrictCut c11280 := physical c11280 f11280 t11280 check11280
theorem check11433 : FifthStrict.CornerKernel.rawCheck f11433 t11433 c11433.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11433 : StrictCut c11433 := physical c11433 f11433 t11433 check11433
theorem check11738 : FifthStrict.CornerKernel.rawCheck f11738 t11738 c11738.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11738 : StrictCut c11738 := physical c11738 f11738 t11738 check11738
theorem check11746 : FifthStrict.CornerKernel.rawCheck f11746 t11746 c11746.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11746 : StrictCut c11746 := physical c11746 f11746 t11746 check11746
theorem check11910 : FifthStrict.CornerKernel.rawCheck f11910 t11910 c11910.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11910 : StrictCut c11910 := physical c11910 f11910 t11910 check11910
theorem check12207 : FifthStrict.CornerKernel.rawCheck f12207 t12207 c12207.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12207 : StrictCut c12207 := physical c12207 f12207 t12207 check12207
theorem check12377 : FifthStrict.CornerKernel.rawCheck f12377 t12377 c12377.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12377 : StrictCut c12377 := physical c12377 f12377 t12377 check12377
theorem check12384 : FifthStrict.CornerKernel.rawCheck f12384 t12384 c12384.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12384 : StrictCut c12384 := physical c12384 f12384 t12384 check12384
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11280
  · exact area11433
  · exact area11738
  · exact area11746
  · exact area11910
  · exact area12207
  · exact area12377
  · exact area12384
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0379
