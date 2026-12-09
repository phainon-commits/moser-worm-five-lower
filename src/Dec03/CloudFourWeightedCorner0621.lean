import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0621
def c21513 : Cut := ⟨21513,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f21513 : AnnotatedLeaf := [⟨⟨12299169821856525,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16152346044214495,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6695998979583360,[2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8479163871762035,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19950631529622945,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8480283790888572,[2, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t21513 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))
def c21524 : Cut := ⟨21524,[(60131020892241743,61310060517579817),(328952055469322472,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1614540466412324),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f21524 : AnnotatedLeaf := [⟨⟨14542037232069644,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8654670734507732,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16768420530897864,[0, 9, 2, 10, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15916177928273533,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5202276760518490,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10974010851660670,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t21524 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def c21538 : Cut := ⟨21538,[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-3767261088295421,-3229080932824647),(-9518938776799475,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f21538 : AnnotatedLeaf := [⟨⟨7928123813656094,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1841457540200319,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26470693678796984,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6337033338301910,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6842328281351219,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨22637957385621407,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t21538 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) .done .done)))
def c21542 : Cut := ⟨21542,[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f21542 : AnnotatedLeaf := [⟨⟨18663251058944483,[0, 6, 2, 10, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15687032185159537,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1285273866916763,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10384478923856361,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5302727928911123,[0, 9, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20734830074139667,[0, 6, 2, 1, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t21542 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (1,0) .done .done) .done) .done)
def c21603 : Cut := ⟨21603,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(3537118876014220,4421398595017775),(0,679924198342819),(-3767261088295421,-3229080932824647),(-4759469388399738,-2719696793371279),(-4305441243766195,-3229080932824647),(-1699810495857050,-1359848396685640),(-538180155470775,0)]⟩
def f21603 : AnnotatedLeaf := [⟨⟨15615345759788498,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨11560649306776387,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨3435714154178936,[0, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨15144118998681975,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨8297708942858883,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨18004056875643254,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 7 .terminal)⟩]
def t21603 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c21655 : Cut := ⟨21655,[(56593902016227524,66026219018932111),(334257733783343802,335142013502347357),(0,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21655 : AnnotatedLeaf := [⟨⟨8144332120163738,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5312450804189849,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13293473754953849,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10258039031252444,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20311110740667161,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14738187586700891,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t21655 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)
def c21710 : Cut := ⟨21710,[(56593902016227524,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21710 : AnnotatedLeaf := [⟨⟨14909664283121711,[0, 9, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13344831881700492,[0, 9, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17125273172417018,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13660675520836915,[0, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10677114407581508,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2340034772270289,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t21710 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) .done (.branch (0,0) .done .done)))
def c21731 : Cut := ⟨21731,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21731 : AnnotatedLeaf := [⟨⟨7362712149286952,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨11851098468512616,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨631193178087649,[0, 9, 2, 7, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7143972892065059,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7251376609368631,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨37817240740607027,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21731 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def cuts : List Cut := [c21513,c21524,c21538,c21542,c21603,c21655,c21710,c21731]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21513,t21513,c21513.box),(f21524,t21524,c21524.box),(f21538,t21538,c21538.box),(f21542,t21542,c21542.box),(f21603,t21603,c21603.box),(f21655,t21655,c21655.box),(f21710,t21710,c21710.box),(f21731,t21731,c21731.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21513 : FifthStrict.CornerKernel.rawCheck f21513 t21513 c21513.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21513 : StrictCut c21513 := physical c21513 f21513 t21513 check21513
theorem check21524 : FifthStrict.CornerKernel.rawCheck f21524 t21524 c21524.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21524 : StrictCut c21524 := physical c21524 f21524 t21524 check21524
theorem check21538 : FifthStrict.CornerKernel.rawCheck f21538 t21538 c21538.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21538 : StrictCut c21538 := physical c21538 f21538 t21538 check21538
theorem check21542 : FifthStrict.CornerKernel.rawCheck f21542 t21542 c21542.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21542 : StrictCut c21542 := physical c21542 f21542 t21542 check21542
theorem check21603 : FifthStrict.CornerKernel.rawCheck f21603 t21603 c21603.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21603 : StrictCut c21603 := physical c21603 f21603 t21603 check21603
theorem check21655 : FifthStrict.CornerKernel.rawCheck f21655 t21655 c21655.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21655 : StrictCut c21655 := physical c21655 f21655 t21655 check21655
theorem check21710 : FifthStrict.CornerKernel.rawCheck f21710 t21710 c21710.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21710 : StrictCut c21710 := physical c21710 f21710 t21710 check21710
theorem check21731 : FifthStrict.CornerKernel.rawCheck f21731 t21731 c21731.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21731 : StrictCut c21731 := physical c21731 f21731 t21731 check21731
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21513
  · exact area21524
  · exact area21538
  · exact area21542
  · exact area21603
  · exact area21655
  · exact area21710
  · exact area21731
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0621
