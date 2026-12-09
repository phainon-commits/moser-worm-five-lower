import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0583
def c20374 : Cut := ⟨20374,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(3537118876014220,4421398595017775),(-4759469388399738,-4419507289228328),(-3229080932824647,-2690900777353873),(-8159090380113836,-6119317785085377),(-4305441243766195,-2681577245261303),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f20374 : AnnotatedLeaf := [⟨⟨17358941593295532,[2, 7, 10, 1, 4, 12, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨619187735033777,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨1691644902279073,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33433860095391611,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18953959711927941,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20374 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) .done (.branch (1,3) .done .done)))
def c20381 : Cut := ⟨20381,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f20381 : AnnotatedLeaf := [⟨⟨3550099099530683,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6909182884754044,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1543278892615731,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16367137482250572,[2, 7, 10, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨43687895678776903,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩]
def t20381 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)
def c20383 : Cut := ⟨20383,[(61310060517579817,63668139768255964),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(-5779355685913967,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-1076360310941549,0)]⟩
def f20383 : AnnotatedLeaf := [⟨⟨3155747126738711,[0, 2, 10, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨4307317983802912,[2, 7, 10, 1, 11, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨36003861488547143,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨329075142468200,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28261592296370968,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20383 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (2,0) .done .done)) .done)
def c20458 : Cut := ⟨20458,[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,2719696793371278),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f20458 : AnnotatedLeaf := [⟨⟨6936881535671848,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9361398718522396,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨34377237756248194,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12379210172334757,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9002865855150739,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t20458 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)
def c20492 : Cut := ⟨20492,[(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(0,10611356628042660),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f20492 : AnnotatedLeaf := [⟨⟨1644935944844589,[0, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨37717405270115094,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5198982287319076,[0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18827421604823351,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8668848930825823,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t20492 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done)
def c20500 : Cut := ⟨20500,[(56593902016227524,61310060517579817),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]⟩
def f20500 : AnnotatedLeaf := [⟨⟨2134524133833481,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36032679842418701,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13215691761530360,[0, 2, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9029142737680580,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11645555562464812,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t20500 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) (.branch (0,1) .done .done) .done))
def c20555 : Cut := ⟨20555,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f20555 : AnnotatedLeaf := [⟨⟨2347886309491815,[0, 6, 2, 10, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨37108350346012525,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6475972989685992,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11435855137562703,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14689529255174899,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t20555 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)
def c20646 : Cut := ⟨20646,[(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(0,10611356628042660),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f20646 : AnnotatedLeaf := [⟨⟨33848952981936272,[2, 7, 10, 1, 8, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨5510897274055115,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6398270908134291,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23805090016866820,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2494382856935437,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t20646 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (1,0) .done .done) .done))
def cuts : List Cut := [c20374,c20381,c20383,c20458,c20492,c20500,c20555,c20646]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20374,t20374,c20374.box),(f20381,t20381,c20381.box),(f20383,t20383,c20383.box),(f20458,t20458,c20458.box),(f20492,t20492,c20492.box),(f20500,t20500,c20500.box),(f20555,t20555,c20555.box),(f20646,t20646,c20646.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20374 : FifthStrict.CornerKernel.rawCheck f20374 t20374 c20374.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20374 : StrictCut c20374 := physical c20374 f20374 t20374 check20374
theorem check20381 : FifthStrict.CornerKernel.rawCheck f20381 t20381 c20381.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20381 : StrictCut c20381 := physical c20381 f20381 t20381 check20381
theorem check20383 : FifthStrict.CornerKernel.rawCheck f20383 t20383 c20383.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20383 : StrictCut c20383 := physical c20383 f20383 t20383 check20383
theorem check20458 : FifthStrict.CornerKernel.rawCheck f20458 t20458 c20458.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20458 : StrictCut c20458 := physical c20458 f20458 t20458 check20458
theorem check20492 : FifthStrict.CornerKernel.rawCheck f20492 t20492 c20492.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20492 : StrictCut c20492 := physical c20492 f20492 t20492 check20492
theorem check20500 : FifthStrict.CornerKernel.rawCheck f20500 t20500 c20500.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20500 : StrictCut c20500 := physical c20500 f20500 t20500 check20500
theorem check20555 : FifthStrict.CornerKernel.rawCheck f20555 t20555 c20555.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20555 : StrictCut c20555 := physical c20555 f20555 t20555 check20555
theorem check20646 : FifthStrict.CornerKernel.rawCheck f20646 t20646 c20646.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20646 : StrictCut c20646 := physical c20646 f20646 t20646 check20646
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20374
  · exact area20381
  · exact area20383
  · exact area20458
  · exact area20492
  · exact area20500
  · exact area20555
  · exact area20646
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0583
