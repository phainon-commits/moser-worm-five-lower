import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0175
def c28744 : Cut := ⟨28744,[(68384298269608258,69563337894946331),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,1359848396685639),(-7534522176590841,-5381801554707744),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f28744 : AnnotatedLeaf := [⟨⟨19862544455423448,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8482246864405195,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7243937686085846,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18567106215053851,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨17901758816959594,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28744 : CornerProof.Search := (.branch (1,3) .done .done)
def c28748 : Cut := ⟨28748,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-679924198342820,0),(-3229080932824647,-1076360310941549)]⟩
def f28748 : AnnotatedLeaf := [⟨⟨8452540176032089,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6677818344204432,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20540984265480941,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18621954779743752,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17764296472466719,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩]
def t28748 : CornerProof.Search := (.branch (1,3) .done .done)
def c28851 : Cut := ⟨28851,[(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(0,14148475504056880),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def f28851 : AnnotatedLeaf := [⟨⟨11769073447572896,[0, 6, 2, 7, 3, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2892024907413586,[0, 6, 2, 7, 11]⟩,.terminal⟩,⟨⟨3132955886205267,[0, 9, 2, 3, 1, 5]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨34043933265355531,[0, 6, 2, 7, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20219606531380654,[0, 6, 2, 7, 1]⟩,.terminal⟩]
def t28851 : CornerProof.Search := (.branch (1,1) .done .done)
def c28910 : Cut := ⟨28910,[(73100456770960552,75458536021636699),(339563412097365133,367860363105478894),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-8610882487532389,-340456279158521),(-5439393586742557,0),(0,1076360310941548)]⟩
def f28910 : AnnotatedLeaf := [⟨⟨1071744084222952,[2, 12, 1, 8, 4, 11, 0]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32603516411510237,[0, 6, 2, 7, 12, 1, 3, 10]⟩,(.rotate 6 .terminal)⟩,⟨⟨18815772034779467,[0, 6, 2, 12, 1, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18528274700819401,[2, 7, 1, 8, 10, 11, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1038286806595877,[2, 7, 12, 1, 3, 4, 11, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t28910 : CornerProof.Search := (.branch (2,0) .done .done)
def c28978 : Cut := ⟨28978,[(58951981266903670,60131020892241743),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28978 : AnnotatedLeaf := [⟨⟨21968837052568671,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6328839020765511,[0, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7024447797444183,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33904851804626383,[2, 10, 1, 7, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2830618362523186,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t28978 : CornerProof.Search := (.branch (1,0) .done .done)
def c29142 : Cut := ⟨29142,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-12916323731298583,-10763603109415486),(0,10878787173485113),(-8610882487532389,0)]⟩
def f29142 : AnnotatedLeaf := [⟨⟨2968763287733860,[0, 8, 5, 12, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨36355889244203543,[0, 5, 12, 1, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5610514154013462,[0, 11, 2, 12, 1, 7]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4516575538215488,[0, 11, 5, 1, 3, 7, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22605851813761580,[0, 11, 5, 1, 7, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t29142 : CornerProof.Search := (.branch (1,0) .done .done)
def c29222 : Cut := ⟨29222,[(0,1179039625338073),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f29222 : AnnotatedLeaf := [⟨⟨20588051009457874,[4, 0, 9, 2, 3, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8425349971923168,[0, 9, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5824941064116756,[0, 9, 8, 10, 1, 6, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨28762049249261026,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8457202743169110,[0, 9, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t29222 : CornerProof.Search := (.branch (1,3) .done .done)
def c29231 : Cut := ⟨29231,[(2358079250676146,3537118876014219),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-4079545190056918,-3399620991714099),(8610882487532388,9687242798473936),(0,679924198342819),(9687242798473936,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f29231 : AnnotatedLeaf := [⟨⟨20588051009457874,[4, 0, 9, 2, 3, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8425349971923168,[0, 9, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5824941064116756,[0, 9, 8, 10, 1, 6, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨28762049249261026,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8457202743169110,[0, 9, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t29231 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c28744,c28748,c28851,c28910,c28978,c29142,c29222,c29231]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28744,t28744,c28744.box),(f28748,t28748,c28748.box),(f28851,t28851,c28851.box),(f28910,t28910,c28910.box),(f28978,t28978,c28978.box),(f29142,t29142,c29142.box),(f29222,t29222,c29222.box),(f29231,t29231,c29231.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28744 : FifthStrict.CornerKernel.rawCheck f28744 t28744 c28744.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28744 : StrictCut c28744 := physical c28744 f28744 t28744 check28744
theorem check28748 : FifthStrict.CornerKernel.rawCheck f28748 t28748 c28748.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28748 : StrictCut c28748 := physical c28748 f28748 t28748 check28748
theorem check28851 : FifthStrict.CornerKernel.rawCheck f28851 t28851 c28851.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28851 : StrictCut c28851 := physical c28851 f28851 t28851 check28851
theorem check28910 : FifthStrict.CornerKernel.rawCheck f28910 t28910 c28910.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28910 : StrictCut c28910 := physical c28910 f28910 t28910 check28910
theorem check28978 : FifthStrict.CornerKernel.rawCheck f28978 t28978 c28978.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28978 : StrictCut c28978 := physical c28978 f28978 t28978 check28978
theorem check29142 : FifthStrict.CornerKernel.rawCheck f29142 t29142 c29142.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29142 : StrictCut c29142 := physical c29142 f29142 t29142 check29142
theorem check29222 : FifthStrict.CornerKernel.rawCheck f29222 t29222 c29222.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29222 : StrictCut c29222 := physical c29222 f29222 t29222 check29222
theorem check29231 : FifthStrict.CornerKernel.rawCheck f29231 t29231 c29231.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29231 : StrictCut c29231 := physical c29231 f29231 t29231 check29231
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28744
  · exact area28748
  · exact area28851
  · exact area28910
  · exact area28978
  · exact area29142
  · exact area29222
  · exact area29231
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0175
