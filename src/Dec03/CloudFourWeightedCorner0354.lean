import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0354
def c29745 : Cut := ⟨29745,[(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f29745 : AnnotatedLeaf := [⟨⟨17536760928349094,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨23296193202921931,[0, 6, 2, 7, 1, 3, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5793093619339684,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨25431546287317225,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩]
def t29745 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def c29796 : Cut := ⟨29796,[(66026219018932111,68384298269608258),(315687859684269147,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9858900875970883,10198862975142293),(-12916323731298583,-9966318977879070),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f29796 : AnnotatedLeaf := [⟨⟨31795979205725702,[7, 10, 3, 5, 12, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨24564080196351609,[0, 9, 6, 2, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨7291114426885772,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8406420208964852,[0, 9, 2, 10, 3, 5]⟩,(.rotate 5 .terminal)⟩]
def t29796 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done .done))
def c29835 : Cut := ⟨29835,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29835 : AnnotatedLeaf := [⟨⟨24621772100154067,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24664085184021954,[2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14011799322659525,[0, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8759937431092388,[2, 10, 1, 3, 5, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t29835 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done .done) .done)
def c29868 : Cut := ⟨29868,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-19037877553598949,-17678029156913310),(-1076360310941549,0),(-19037877553598949,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]⟩
def f29868 : AnnotatedLeaf := [⟨⟨45862518422540610,[4, 11, 0, 6, 2, 7, 1, 9, 8]⟩,(.cut 0 5 true (.side 11 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨5414073557003945,[2, 7, 1, 10, 11, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10732188664545928,[4, 11, 0, 6, 2, 1, 9, 8]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10048813393837451,[2, 1, 5, 11, 0, 6]⟩,(.rotate 1 .terminal)⟩]
def t29868 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done .done) .done)
def c30026 : Cut := ⟨30026,[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-8072702332061615,-7534522176590841),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-1076360310941549)]⟩
def f30026 : AnnotatedLeaf := [⟨⟨37899087430770754,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5767302903629514,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15695741770855159,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12695461932672506,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩]
def t30026 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done .done))
def c30027 : Cut := ⟨30027,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-2152720621883098,-16886697162788)]⟩
def f30027 : AnnotatedLeaf := [⟨⟨18621967533937897,[0, 6, 2, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19075215925331957,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11650885302407827,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22709525276250253,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t30027 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done .done))
def c30099 : Cut := ⟨30099,[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,10611356628042660),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(-5439393586742557,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f30099 : AnnotatedLeaf := [⟨⟨12227000262544463,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨17503860313106365,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22604095527174447,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19722637935102659,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t30099 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done .done))
def c30114 : Cut := ⟨30114,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,10611356628042660),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f30114 : AnnotatedLeaf := [⟨⟨15270673807877708,[0, 9, 2, 7, 1, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11618888260271585,[0, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27353857464705825,[0, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17814174505072816,[0, 9, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t30114 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) .done .done))
def cuts : List Cut := [c29745,c29796,c29835,c29868,c30026,c30027,c30099,c30114]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29745,t29745,c29745.box),(f29796,t29796,c29796.box),(f29835,t29835,c29835.box),(f29868,t29868,c29868.box),(f30026,t30026,c30026.box),(f30027,t30027,c30027.box),(f30099,t30099,c30099.box),(f30114,t30114,c30114.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29745 : FifthStrict.CornerKernel.rawCheck f29745 t29745 c29745.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29745 : StrictCut c29745 := physical c29745 f29745 t29745 check29745
theorem check29796 : FifthStrict.CornerKernel.rawCheck f29796 t29796 c29796.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29796 : StrictCut c29796 := physical c29796 f29796 t29796 check29796
theorem check29835 : FifthStrict.CornerKernel.rawCheck f29835 t29835 c29835.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29835 : StrictCut c29835 := physical c29835 f29835 t29835 check29835
theorem check29868 : FifthStrict.CornerKernel.rawCheck f29868 t29868 c29868.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29868 : StrictCut c29868 := physical c29868 f29868 t29868 check29868
theorem check30026 : FifthStrict.CornerKernel.rawCheck f30026 t30026 c30026.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30026 : StrictCut c30026 := physical c30026 f30026 t30026 check30026
theorem check30027 : FifthStrict.CornerKernel.rawCheck f30027 t30027 c30027.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30027 : StrictCut c30027 := physical c30027 f30027 t30027 check30027
theorem check30099 : FifthStrict.CornerKernel.rawCheck f30099 t30099 c30099.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30099 : StrictCut c30099 := physical c30099 f30099 t30099 check30099
theorem check30114 : FifthStrict.CornerKernel.rawCheck f30114 t30114 c30114.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30114 : StrictCut c30114 := physical c30114 f30114 t30114 check30114
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29745
  · exact area29796
  · exact area29835
  · exact area29868
  · exact area30026
  · exact area30027
  · exact area30099
  · exact area30114
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0354
