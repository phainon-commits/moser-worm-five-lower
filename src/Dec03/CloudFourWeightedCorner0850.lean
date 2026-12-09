import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0850
def c29149 : Cut := ⟨29149,[(61310060517579817,66026219018932111),(141484755040568805,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f29149 : AnnotatedLeaf := [⟨⟨18490741701562428,[0, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨20691664095854770,[4, 0, 8, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27544725709272847,[4, 0, 2, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5330462531237889,[4, 7, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t29149 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (2,0) (.branch (0,1) (.branch (1,1) .done .done) .done) .done)) .done)
def c29227 : Cut := ⟨29227,[(0,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f29227 : AnnotatedLeaf := [⟨⟨10476022559122830,[0, 2, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5361237259479277,[0, 2, 5, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨32226753401965223,[0, 9, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨23993580817360604,[0, 9, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t29227 : CornerProof.Search := (.branch (0,3) (.branch (1,0) (.branch (0,0) .done (.branch (0,1) .done (.branch (2,1) .done .done))) .done) .done)
def c29288 : Cut := ⟨29288,[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(1359848396685639,2719696793371278),(10763603109415485,11827134286314522),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,6458161865649291)]⟩
def f29288 : AnnotatedLeaf := [⟨⟨10589456899628549,[0, 10, 1, 4, 7, 12]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12741844180929240,[0, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5040760018729685,[0, 9, 10, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨43685532938640460,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t29288 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done (.branch (0,3) (.branch (1,3) .done (.branch (0,0) .done .done)) .done)) .done)
def c29547 : Cut := ⟨29547,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f29547 : AnnotatedLeaf := [⟨⟨28071437377807896,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26652023110023345,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7313109661782103,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10021023888314590,[2, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t29547 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (0,3) .done (.branch (1,1) .done (.branch (1,0) .done .done)))))
def c29624 : Cut := ⟨29624,[(14148475504056880,16506554754733027),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-19037877553598949,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]⟩
def f29624 : AnnotatedLeaf := [⟨⟨19284618175909937,[5, 0, 9, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4964698333347018,[9, 2, 7, 10, 1, 4, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10022751026765061,[9, 2, 7, 10, 1, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨37785526501905918,[5, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t29624 : CornerProof.Search := (.branch (1,0) (.branch (1,1) (.branch (0,1) .done .done) .done) (.branch (0,1) .done (.branch (1,1) .done .done)))
def c29651 : Cut := ⟨29651,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,1359848396685639),(-2152720621883098,0)]⟩
def f29651 : AnnotatedLeaf := [⟨⟨29296684286458273,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6226115876432862,[0, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21723690128065019,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14811103746971781,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t29651 : CornerProof.Search := (.branch (0,1) (.branch (2,0) (.branch (1,1) (.branch (2,1) .done (.branch (0,0) .done .done)) .done) .done) .done)
def c29738 : Cut := ⟨29738,[(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(0,7074237752028440),(0,5439393586742556),(-4843621399236970,-4305441243766195),(-5439393586742557,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29738 : AnnotatedLeaf := [⟨⟨39638119462400889,[0, 2, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9532992349508676,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15676857004363035,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7209625221655334,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t29738 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done) .done)
def c29863 : Cut := ⟨29863,[(4716158501352293,9432317002704587),(311266461089251372,339563412097365133),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]⟩
def f29863 : AnnotatedLeaf := [⟨⟨11372874998933703,[5, 11, 2, 7, 12, 1, 8]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨29800163810483390,[2, 7, 1, 9, 8, 5, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23895809591011849,[2, 7, 12, 1, 4, 10, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6988745637498993,[5, 11, 2, 12, 1, 9]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩]
def t29863 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (2,3) .done (.branch (1,3) .done .done))) (.branch (1,3) .done .done))
def cuts : List Cut := [c29149,c29227,c29288,c29547,c29624,c29651,c29738,c29863]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29149,t29149,c29149.box),(f29227,t29227,c29227.box),(f29288,t29288,c29288.box),(f29547,t29547,c29547.box),(f29624,t29624,c29624.box),(f29651,t29651,c29651.box),(f29738,t29738,c29738.box),(f29863,t29863,c29863.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29149 : FifthStrict.CornerKernel.rawCheck f29149 t29149 c29149.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29149 : StrictCut c29149 := physical c29149 f29149 t29149 check29149
theorem check29227 : FifthStrict.CornerKernel.rawCheck f29227 t29227 c29227.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29227 : StrictCut c29227 := physical c29227 f29227 t29227 check29227
theorem check29288 : FifthStrict.CornerKernel.rawCheck f29288 t29288 c29288.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29288 : StrictCut c29288 := physical c29288 f29288 t29288 check29288
theorem check29547 : FifthStrict.CornerKernel.rawCheck f29547 t29547 c29547.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29547 : StrictCut c29547 := physical c29547 f29547 t29547 check29547
theorem check29624 : FifthStrict.CornerKernel.rawCheck f29624 t29624 c29624.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29624 : StrictCut c29624 := physical c29624 f29624 t29624 check29624
theorem check29651 : FifthStrict.CornerKernel.rawCheck f29651 t29651 c29651.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29651 : StrictCut c29651 := physical c29651 f29651 t29651 check29651
theorem check29738 : FifthStrict.CornerKernel.rawCheck f29738 t29738 c29738.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29738 : StrictCut c29738 := physical c29738 f29738 t29738 check29738
theorem check29863 : FifthStrict.CornerKernel.rawCheck f29863 t29863 c29863.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29863 : StrictCut c29863 := physical c29863 f29863 t29863 check29863
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29149
  · exact area29227
  · exact area29288
  · exact area29547
  · exact area29624
  · exact area29651
  · exact area29738
  · exact area29863
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0850
