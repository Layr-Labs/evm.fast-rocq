From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Stdlib Require Import NArith.
From InitE.InitE Require Import NatE SubmissionModel Challenge.
From InitE.Baseline Require Import Artifacts Submission BitmapImageFacts.
From SubmissionLiterals Require Import Values.
Require Candidate.ProofBatch0175.
Open Scope N_scope.
Definition submission : Submission :=
 Build_Submission Artifacts.code claimedScore (anchorPc baselineSubmission)
  (names baselineSubmission) (first baselineSubmission) (extra baselineSubmission).
Fixpoint same_rom (xs ys : list (word 8)) : bool :=
 match xs, ys with
 | nil, nil => true
 | x :: tx, y :: ty =>
   if N.eqb (w2n x) (w2n y) then same_rom tx ty else false
 | _, _ => false
 end.
Lemma same_rom_sound xs ys : same_rom xs ys = true -> xs = ys.
Proof.
 revert ys; induction xs as [|x tx IH]; intros [|y ty]; cbn [same_rom];
   try discriminate; try reflexivity.
 destruct (N.eqb (w2n x) (w2n y)) eqn:E; [|discriminate].
 intro H; f_equal; [apply w2n_11; now apply N.eqb_eq|exact (IH ty H)].
Qed.
Lemma submitted_code_binding : submittedCode = Artifacts.code.
Proof. apply same_rom_sound; vm_cast_no_check (eq_refl true). Qed.
Definition certificate : Certificate
 (Build_Submission submittedCode claimedScore (anchorPc submission)
  (names submission) (first submission) (extra submission)) claimedScore.
Proof. rewrite submitted_code_binding; exact Candidate.ProofBatch0175.IRPhaseNestLogRushPaid.phase_literal_certificate. Qed.
